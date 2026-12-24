module

public import MLIR.Semantics

/-! Extensible, typed SSA. A dialect owns its operation semantics and assembly.
The core binds its results and supplies lexically scoped region evaluators. -/
namespace MLIR.SSA
@[expose] public section

inductive Target where
  | p32 | p64
  deriving DecidableEq

def Target.bits : Target → Nat
  | .p32 => 32
  | .p64 => 64

def Target.limit (t : Target) := 2 ^ (t.bits - 1)

abbrev Shape := List (Option UInt32)
inductive Layout where
  | identity | strided
  deriving DecidableEq

inductive Ty where
  | int (width : Nat) (valid : 0 < width ∧ width < 2^24 := by decide)
  | index
  | memref (shape : Shape) (layout : Layout := .identity)
  deriving DecidableEq

abbrev Ctx := List Ty
abbrev flag := Ty.int 1
abbrev word := Ty.int 32

def Ty.text : Ty → String
  | .int w _ => s!"i{w}"
  | .index => "index"
  | .memref shape layout =>
    let dims := shape.map fun d => (d.map toString).getD "?"
    let strides := String.intercalate ", " (shape.map fun _ => "?")
    let suffix := match layout with
      | .identity => ""
      | .strided => ", strided<[" ++ strides ++ "], offset: ?>"
    "memref<" ++ String.intercalate "x" (dims ++ ["i32"]) ++ suffix ++ ">"

structure View where
  base : Ref
  sizes : List Nat
  offset : Nat := 0
  strides : List Nat := []

abbrev Value (t : Target) : Ty → Type
  | .int n _ => BitVec n
  | .index => BitVec t.bits
  | .memref .. => View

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
abbrev Names := Pack (fun _ : Ty => String)
abbrev Vars (Γ : Ctx) := Pack (Var Γ)

structure Signature where
  args : Ctx
  results : Ctx

structure Printer where
  next : Nat := 0
  functions : List String := []

abbrev Print := StateM Printer

def fresh (tag := "%v") : Print String := do
  let n := (← get).next
  modify fun s => { s with next := n + 1 }
  return tag ++ toString n

def freshNames : (Γ : Ctx) → Print (Names Γ)
  | [] => pure .nil
  | _ :: ts => do return .cons (← fresh) (← freshNames ts)

def names : Names Γ → List String
  | .nil => []
  | .cons x xs => x :: names xs

def csv := String.intercalate ", "
def types (Γ : Ctx) := csv (Γ.map Ty.text)
def tuple (Γ : Ctx) := "(" ++ types Γ ++ ")"
def operands (xs : Names Γ) := csv (names xs)

def typed (xs : Names Γ) :=
  csv ((names xs).zipWith (fun x t => x ++ ": " ++ t.text) Γ)

def terminator (kind : String) (xs : Names Γ) :=
  if Γ.isEmpty then kind else kind ++ " " ++ operands xs ++ " : " ++ types Γ

abbrev Run (t : Target) (s : Signature) := Vals t s.args → Exec (Vals t s.results)
abbrev Render (s : Signature) := Names s.args → String → String → Print String

structure Op (t : Target) (I O : Ctx) (arity : Nat := 0) where
  region : Fin arity → Signature
  eval : Vals t I → ((k : Fin arity) → Run t (region k)) → Exec (Vals t O)
  render : Names I → ((k : Fin arity) → Render (region k)) → String → Print String

def Op.simple (run : Vals t I → Exec (Vals t O)) (text : Names I → String) : Op t I O :=
  ⟨Fin.elim0, fun xs _ => run xs, fun xs _ _ => pure (text xs)⟩

inductive Block (t : Target) : Ctx → Ctx → Type where
  | ret (values : Vars Γ O) : Block t Γ O
  | bind (op : Op t I R n) (args : Vars Γ I)
      (regions : (k : Fin n) → Block t ((op.region k).args ++ Γ) (op.region k).results)
      (rest : Block t (R ++ Γ) O) : Block t Γ O

def Block.letE (op : Op t I R) (args : Vars Γ I) (rest : Block t (R ++ Γ) O) : Block t Γ O :=
  .bind op args (fun k => Fin.elim0 k) rest

def Block.eval (p : Block t Γ O) (ρ : Vals t Γ) (h : Heap) : Except Fault (Vals t O × Heap) :=
  match p with
  | .ret vs => .ok (ρ.select vs, h)
  | .bind op args regions rest => do
    let (ys, h') ← op.eval (ρ.select args) (fun k xs => (regions k).eval (xs.append ρ)) h
    rest.eval (ys.append ρ) h'

def Block.render (p : Block t Γ O) (ρ : Names Γ) (indent : String)
    (finish : Names O → String) : Print String := do
  match p with
  | .ret vs => return indent ++ finish (ρ.select vs) ++ "\n"
  | .bind (R := R) op args regions rest =>
    let ys ← freshNames R
    let lhs := if R.isEmpty then "" else operands ys ++ " = "
    let rhs ← op.render (ρ.select args)
      (fun k xs pad term => (regions k).render (xs.append ρ) pad (terminator term)) indent
    let tail ← rest.render (ys.append ρ) indent finish
    return indent ++ lhs ++ rhs ++ "\n" ++ tail

abbrev Pre (t : Target) (I : Ctx) := Vals t I → Heap → Prop

def Safe (P : Pre t I) (run : Vals t I → Exec (Vals t O)) : Prop :=
  ∀ ρ h, P ρ h → ∃ ys h', run ρ h = .ok (ys, h')

end
end MLIR.SSA
