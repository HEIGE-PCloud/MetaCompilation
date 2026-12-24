module
public import MLIR.SSA.Core
public import MLIR.Emit

open MetaCompilation.Runtime

namespace MLIR.SSA
@[expose] public section

/-- A branch can only target a later block with exactly these block arguments.
Loops are structured. The unstructured graph is acyclic. -/
structure Edge (labels : List Ctx) (Γ : Ctx) where
  {args : Ctx}
  label : Var labels args
  values : Vars Γ args

inductive Exit (labels : List Ctx) (Γ O : Ctx) where
  | ret (values : Vars Γ O)
  | br (dest : Edge labels Γ)
  | cond (test : Var Γ flag) (yes no : Edge labels Γ)

abbrev Entries (t : Target) (O : Ctx) (σ : Type := Heap) := Pack (fun I => Vals t I → ActionOn σ (Vals t O))
abbrev Labels := Pack (fun _ : Ctx => String)

def Edge.jump (e : Edge L Γ) (fs : Entries t O σ L) (xs : Vals t Γ) : ActionOn σ (Vals t O) :=
  fs.get e.label (xs.select e.values)

def Exit.eval (exit : Exit L Γ O) (fs : Entries t O σ L) (xs : Vals t Γ) : ActionOn σ (Vals t O) :=
  match exit with
  | .ret vs => fun h => .ok (xs.select vs, h)
  | .br dest => dest.jump fs xs
  | .cond c yes no => (if xs.get c = 1 then yes else no).jump fs xs

def Edge.text (e : Edge L Γ) (labels : Labels L) (xs : Names Γ) :=
  let args := xs.select e.values
  labels.get e.label ++ (if e.args.isEmpty then "" else "(" ++ operands args ++ " : " ++ types e.args ++ ")")

def Exit.text (exit : Exit L Γ O) (labels : Labels L) (xs : Names Γ) :=
  match exit with
  | .ret vs => terminator "func.return" (xs.select vs)
  | .br dest => "cf.br " ++ dest.text labels xs
  | .cond c yes no =>
    "cf.cond_br " ++ xs.get c ++ ", " ++ yes.text labels xs ++ ", " ++ no.text labels xs

inductive CFG (t : Target) (O : Ctx) : List Ctx → (σ : Type := Heap) → Type 1 where
  | nil : CFG t O [] σ
  | cons (code : Block t I Y σ) (exit : Exit L Y O) (tail : CFG t O L σ) : CFG t O (I :: L) σ

def CFG.entries : CFG t O L σ → Entries t O σ L
  | .nil => .nil
  | .cons code exit tail =>
    let fs := tail.entries
    .cons (fun xs h => do
      let (ys, h') ← code.eval xs h
      exit.eval fs ys h') fs

def CFG.render : CFG t O L σ → Print (Labels L × String)
  | .nil => pure (.nil, "")
  | .cons (I := I) code exit tail => do
    let label ← fresh "^bb"
    let args ← freshNames I
    let (labels, rest) ← tail.render
    let body ← code.render args "    " (exit.text labels)
    let params := if I.isEmpty then "" else "(" ++ typed args ++ ")"
    return (.cons label labels, "  " ++ label ++ params ++ ":\n" ++ body ++ rest)

structure Func (t : Target) (I O : Ctx) (σ : Type := Heap) where
  {values : Ctx}
  {labels : List Ctx}
  entry : Block t I values σ
  exit : Exit labels values O
  blocks : CFG t O labels σ

def Func.eval (f : Func t I O σ) (xs : Vals t I) : ActionOn σ (Vals t O) := fun h => do
  let (ys, h') ← f.entry.eval xs h
  f.exit.eval f.blocks.entries ys h'

def Vars.all : (Γ : Ctx) → Vars Γ Γ
  | [] => .nil
  | _ :: ts => .cons .here (weaken (all ts))
where
  weaken {Γ Δ : Ctx} {a : Ty} : Vars Γ Δ → Vars (a :: Γ) Δ
    | .nil => .nil
    | .cons v vs => .cons (.there v) (weaken vs)

def Func.single (body : Block t I O σ) : Func t I O σ :=
  ⟨body, .ret (Vars.all O), .nil⟩

def resultText (O : Ctx) :=
  match O.flatMap Ty.leaves with
  | [] => ""
  | [a] => " -> " ++ a.text
  | _ => " -> " ++ tuple O

def Func.render (f : Func t I O σ) (name : String) (internal : Bool) : Print String := do
  let xs ← freshNames I
  let (labels, blocks) ← f.blocks.render
  let entry ← f.entry.render xs "    " (f.exit.text labels)
  let vis := if internal then "private " else ""
  return "  func.func " ++ vis ++ "@" ++ name ++ "(" ++ typed xs ++ ")" ++ resultText O ++
    " {\n" ++ entry ++ blocks ++ "  }\n"

def callText (O : Ctx) (sym : String) (xs : Names I) :=
  "func.call @" ++ sym ++ "(" ++ operands xs ++ ") : " ++ tuple I ++ " -> " ++ tuple O

/-- A call carries its typed definition. Each call site gets a fresh private
symbol disjoint from exported identifiers. Callee faults propagate to the caller. -/
def Func.call (f : Func t I O σ) : Op t I O 0 σ where
  region := Fin.elim0
  eval xs _ := f.eval xs
  render xs _ _ := do
    let sym ← fresh "callee$"
    let body ← f.render sym true
    modify fun s => {s with functions := body :: s.functions}
    return callText O sym xs

/-- Each self-reference has the signature of its enclosing function. -/
def recursiveRef (name : String) (run : Vals t I → ActionOn σ (Vals t O)) : Op t I O 0 σ :=
  .simple run (callText O name)

def recursiveRun (build : Op t I O 0 σ → Func t I O σ) :
    Nat → Vals t I → ActionOn σ (Vals t O)
  | 0, _, _ => .error .assertionFailed
  | n + 1, xs, w => (build (recursiveRef "" (recursiveRun build n))).eval xs w

/-- The bound is a semantic obligation on live frames. Rendering binds one
private symbol and emits ordinary calls to it, independent of this bound.
As for other operations, the builder must use its argument as an operation
and keep the semantics and assembly in sync. -/
def recursiveCall (depth : Nat) (build : Op t I O 0 σ → Func t I O σ) : Op t I O 0 σ where
  region := Fin.elim0
  eval xs _ := recursiveRun build depth xs
  render xs _ _ := do
    let sym ← fresh "recursive$"
    let body ← (build (recursiveRef sym (fun _ _ => .error .assertionFailed))).render sym true
    modify fun s => {s with functions := body :: s.functions}
    return callText O sym xs

structure Verified (P : Pre t I σ) (O : Ctx) where
  code : Func t I O σ
  safe : Safe P code.eval

/-- The exported entry is certified for P. Internal functions are only
reachable through calls whose evaluation is included in that proof. -/
def Verified.emitDefs {P : Pre t I σ} (f : Verified P O) (name : String)
    (_valid : (validName name && !(importPrefix.toList.isPrefixOf name.toList)) = true := by decide) : String :=
  let (entry, state) := (f.code.render name false).run {}
  String.join state.imports.reverse ++ String.join state.functions.reverse ++ entry

/-- Render two certified exports in a shared naming context. Their private
callees receive distinct symbols and common imports are declared once. -/
def Verified.emitPairDefs {P : Pre t I σ} {Q : Pre t J σ}
    (f : Verified P O) (g : Verified Q R) (first second : String)
    (_valid : (validName first && validName second && first != second &&
      !(importPrefix.toList.isPrefixOf first.toList) &&
      !(importPrefix.toList.isPrefixOf second.toList)) = true := by decide) : String :=
  let (left, state) := (f.code.render first false).run {}
  let (right, state) := (g.code.render second false).run state
  String.join state.imports.reverse ++ String.join state.functions.reverse ++ left ++ right

def emitModule (t : Target) (defs : String) : String :=
  s!"// Required index width: {t.bits}\n" ++ "module {\n" ++ defs ++ "}\n"

def Verified.emit {P : Pre t I σ} (f : Verified P O) (name : String)
    (valid : (validName name && !(importPrefix.toList.isPrefixOf name.toList)) = true := by decide) : String :=
  emitModule t (f.emitDefs name valid)

end
end MLIR.SSA
