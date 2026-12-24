module

public import MLIR.Semantics
public import MetaCompilation.Runtime.Quad
public import MetaCompilation.Runtime.IndexWidth

/-! Extensible, typed SSA. A dialect owns its operation semantics and assembly.
The core binds its results and supplies lexically scoped region evaluators. -/
open MetaCompilation.Runtime

namespace MLIR.SSA
@[expose] public section

abbrev Target := IndexWidth

abbrev Shape := List (Option UInt32)
inductive Layout where
  | identity | strided
  deriving DecidableEq

inductive Ty where
  | int (width : Nat) (valid : 0 < width ∧ width < 2^24 := by decide)
  | index
  | ptr
  | vec4
  | prod (left right : Ty)
  | memref (shape : Shape) (layout : Layout := .identity)
  deriving DecidableEq

abbrev Ctx := List Ty
abbrev flag := Ty.int 1
abbrev word := Ty.int 32

def Ty.text : Ty → String
  | .int w _ => s!"i{w}"
  | .index => "index"
  | .vec4 => "vector<4xi32>"
  | .ptr => "!llvm.ptr"
  | .prod a b => a.text ++ ", " ++ b.text
  | .memref shape layout =>
    let dims := shape.map fun d => (d.map toString).getD "?"
    let strides := String.intercalate ", " (shape.map fun _ => "?")
    let suffix := match layout with
      | .identity => ""
      | .strided => ", strided<[" ++ strides ++ "], offset: ?>"
    "memref<" ++ String.intercalate "x" (dims ++ ["i32"]) ++ suffix ++ ">"

/-- Byte offset from a stable allocation identity. -/
structure Pointer where
  base : Ref
  offset : Nat := 0

structure View where
  base : Ref
  sizes : List Nat
  offset : Nat := 0
  strides : List Nat := []

abbrev Value (t : Target) : Ty → Type
  | .int n _ => BitVec n
  | .index => BitVec t.bits
  | .memref .. => View
  | .vec4 => Quad
  | .ptr => Pointer
  | .prod a b => Value t a × Value t b

/-- A heterogeneous list in signature order. -/
inductive Pack (F : α → Type) : List α → Type where
  | nil : Pack F []
  | cons : F a → Pack F as → Pack F (a :: as)

syntax "ᵖ[" term,* "]" : term
macro_rules
  | `(ᵖ[]) => `(Pack.nil)
  | `(ᵖ[$x, $xs,*]) => `(Pack.cons $x ᵖ[$xs,*])
  | `(ᵖ[$x]) => `(Pack.cons $x Pack.nil)

namespace Pack

def get : Pack F Γ → Var Γ a → F a
  | .cons x _, .here => x
  | .cons _ xs, .there i => xs.get i

def append : Pack F Γ → Pack F Δ → Pack F (Γ ++ Δ)
  | .nil, ys => ys
  | .cons x xs, ys => .cons x (xs.append ys)

def select (xs : Pack F Γ) : Pack (Var Γ) Δ → Pack F Δ
  | .nil => .nil
  | .cons v vs => .cons (xs.get v) (xs.select vs)

end Pack

abbrev Vals (t : Target) := Pack (Value t)
/-- Products group registers for the verified compiler. The printer
expands them into ordinary multi-operand MLIR in left-to-right order. -/
abbrev RegNames : Ty → Type
  | .prod a b => RegNames a × RegNames b
  | _ => String

abbrev Names := Pack RegNames
abbrev Vars (Γ : Ctx) := Pack (Var Γ)

structure Signature where
  args : Ctx
  results : Ctx

structure Printer where
  next : Nat := 0
  functions : List String := []
  /-- Complete external declarations supplied by the calling dialect. -/
  imports : List String := []

abbrev Print := StateM Printer

def fresh (tag := "%v") : Print String := do
  let n := (← get).next
  modify fun s => { s with next := n + 1 }
  return tag ++ toString n

def freshRegs : (a : Ty) → Print (RegNames a)
  | .prod a b => do return (← freshRegs a, ← freshRegs b)
  | .int .. | .memref .. | .ptr | .vec4 | .index => fresh

def freshNames : (Γ : Ctx) → Print (Names Γ)
  | [] => pure .nil
  | a :: ts => do return .cons (← freshRegs a) (← freshNames ts)

def regList : (a : Ty) → RegNames a → List String
  | .prod a b, (x, y) => regList a x ++ regList b y
  | .int .., x | .memref .., x | .ptr, x | .vec4, x | .index, x => [x]

def Ty.leaves : Ty → Ctx
  | .prod a b => a.leaves ++ b.leaves
  | a => [a]

def names : Names Γ → List String
  | .nil => []
  | .cons (a := a) x xs => regList a x ++ names xs

def csv := String.intercalate ", "
def types (Γ : Ctx) := csv (Γ.map Ty.text)
def tuple (Γ : Ctx) := "(" ++ types Γ ++ ")"
def operands (xs : Names Γ) := csv (names xs)

def typed (xs : Names Γ) :=
  csv ((names xs).zipWith (fun x t => x ++ ": " ++ t.text) (Γ.flatMap Ty.leaves))

def terminator (kind : String) (xs : Names Γ) :=
  if Γ.isEmpty then kind else kind ++ " " ++ operands xs ++ " : " ++ types Γ

/-- A block uses one heap representation throughout, including regions and calls. -/
abbrev ActionOn (σ α : Type) := σ → Except Fault (α × σ)
abbrev Run (t : Target) (s : Signature) (σ : Type := Heap) :=
  Vals t s.args → ActionOn σ (Vals t s.results)
abbrev Render (s : Signature) := Names s.args → String → String → Print String

structure Op (t : Target) (I O : Ctx) (arity : Nat := 0) (σ : Type := Heap) where
  region : Fin arity → Signature
  eval : Vals t I → ((k : Fin arity) → Run t (region k) σ) → ActionOn σ (Vals t O)
  render : Names I → ((k : Fin arity) → Render (region k)) → String → Print String

def Op.simple (run : Vals t I → ActionOn σ (Vals t O)) (text : Names I → String) : Op t I O 0 σ :=
  ⟨Fin.elim0, fun xs _ => run xs, fun xs _ _ => pure (text xs)⟩

inductive Block (t : Target) : Ctx → Ctx → (σ : Type := Heap) → Type 1 where
  | ret (values : Vars Γ O) : Block t Γ O σ
  | pair (x : Var Γ a) (y : Var Γ b) (rest : Block t (.prod a b :: Γ) O σ) : Block t Γ O σ
  | fst (x : Var Γ (.prod a b)) (rest : Block t (a :: Γ) O σ) : Block t Γ O σ
  | snd (x : Var Γ (.prod a b)) (rest : Block t (b :: Γ) O σ) : Block t Γ O σ
  | bind (op : Op t I R n σ) (args : Vars Γ I)
      (regions : (k : Fin n) → Block t ((op.region k).args ++ Γ) (op.region k).results σ)
      (rest : Block t (R ++ Γ) O σ) : Block t Γ O σ

def Block.letE (op : Op t I R 0 σ) (args : Vars Γ I) (rest : Block t (R ++ Γ) O σ) : Block t Γ O σ :=
  .bind op args (fun k => Fin.elim0 k) rest

def Block.eval (p : Block t Γ O σ) (ρ : Vals t Γ) (h : σ) : Except Fault (Vals t O × σ) :=
  match p with
  | .ret vs => .ok (ρ.select vs, h)
  | .pair x y rest => rest.eval (.cons (ρ.get x, ρ.get y) ρ) h
  | .fst x rest => rest.eval (.cons (ρ.get x).1 ρ) h
  | .snd x rest => rest.eval (.cons (ρ.get x).2 ρ) h
  | .bind op args regions rest => do
    let (ys, h') ← op.eval (ρ.select args) (fun k xs => (regions k).eval (xs.append ρ)) h
    rest.eval (ys.append ρ) h'

def Block.render (p : Block t Γ O σ) (ρ : Names Γ) (indent : String)
    (finish : Names O → String) : Print String := do
  match p with
  | .ret vs => return indent ++ finish (ρ.select vs) ++ "\n"
  | .pair x y rest => rest.render (.cons (ρ.get x, ρ.get y) ρ) indent finish
  | .fst x rest => rest.render (.cons (ρ.get x).1 ρ) indent finish
  | .snd x rest => rest.render (.cons (ρ.get x).2 ρ) indent finish
  | .bind (R := R) op args regions rest =>
    let ys ← freshNames R
    let lhs := if R.isEmpty then "" else operands ys ++ " = "
    let rhs ← op.render (ρ.select args)
      (fun k xs pad term => (regions k).render (xs.append ρ) pad (terminator term)) indent
    let tail ← rest.render (ys.append ρ) indent finish
    return indent ++ lhs ++ rhs ++ "\n" ++ tail

abbrev Pre (t : Target) (I : Ctx) (σ : Type := Heap) := Vals t I → σ → Prop

def Safe (P : Pre t I σ) (run : Vals t I → ActionOn σ (Vals t O)) : Prop :=
  ∀ ρ h, P ρ h → ∃ ys h', run ρ h = .ok (ys, h')

end
end MLIR.SSA
