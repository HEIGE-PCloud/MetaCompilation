module

public import MLIR.Safety

namespace MLIR

private def typeName : Ty → String
  | .i1 => "i1"
  | .i32 => "i32"
  | .index => "index"
  | .memref n => s!"memref<{n}xi32>"

private abbrev Names := Env (fun _ => String)

private def arguments : (Γ : Context) → Nat → Names Γ
  | [], _ => Env.empty (F := fun _ => String)
  | _ :: ts, i => Env.push (arguments ts (i + 1)) s!"%arg{i}"

private def expr (names : Names Γ) : Op Γ t → String
  | .const x => s!"arith.constant {x} : i32"
  | .index x => s!"arith.constant {x} : index"
  | .add x y => s!"arith.addi {names x}, {names y} : i32"
  | .divu x y => s!"arith.divui {names x}, {names y} : i32"
  | .ult x y => s!"arith.cmpi ult, {names x}, {names y} : index"
  | .alloc n => s!"memref.alloc() : {typeName (.memref n)}"
  | .load (n := n) a i => s!"memref.load {names a}[{names i}] : {typeName (.memref n)}"

private def fresh : StateM Nat String := do
  let n ← get
  set (n + 1)
  return s!"%v{n}"

private def block (p : Block Γ) (names : Names Γ) (indent term : String) : StateM Nat String := do
  let finish (x : String) := s!"{indent}{term} {x} : i32\n"
  match p with
  | .ret x => return finish (names x)
  | .letE op body =>
    let x ← fresh
    let rest ← block body (Env.push names x) indent term
    return s!"{indent}{x} = {expr names op}\n" ++ rest
  | .store (n := n) x a i body =>
    let rest ← block body names indent term
    return s!"{indent}memref.store {names x}, {names a}[{names i}] : {typeName (.memref n)}\n" ++ rest
  | .dealloc (n := n) a body =>
    let rest ← block body names indent term
    return s!"{indent}memref.dealloc {names a} : {typeName (.memref n)}\n" ++ rest
  | .branch c yes no =>
    let x ← fresh
    let lhs ← block yes names (indent ++ "  ") "scf.yield"
    let rhs ← block no names (indent ++ "  ") "scf.yield"
    return s!"{indent}{x} = scf.if {names c} -> (i32) " ++ "{\n" ++ lhs ++
      indent ++ "} else {\n" ++ rhs ++ indent ++ "}\n" ++ finish x

/-- Restrict exported function names to a simple subset of bare MLIR symbols. -/
@[expose] public def validName (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => (c.isAlpha || c == '_') && cs.all (fun x => x.isAlphanum || x == '_')

/-- Emit one function. Its precondition is a caller obligation, erased from the text. -/
public def Verified.emit {Γ : Context} {P : Pre Γ} (p : Verified P) (name : String)
    (_valid : validName name = true := by decide) : String :=
  let args := Γ.zipIdx.map fun (t, i) => s!"%arg{i}: {typeName t}"
  let body : String := (block p.code (arguments Γ 0) "    " "func.return").run' 0
  "module {\n  func.func @" ++ name ++ "(" ++ String.intercalate ", " args ++ ") -> i32 {\n" ++
    body ++ "  }\n}\n"

end MLIR
