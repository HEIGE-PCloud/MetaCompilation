module
public import MLIR.SSA.Core
public import MLIR.Emit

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

abbrev Entries (t : Target) (O : Ctx) := Pack (fun I => Vals t I → Exec (Vals t O))
abbrev Labels := Pack (fun _ : Ctx => String)

def Edge.jump (e : Edge L Γ) (fs : Entries t O L) (xs : Vals t Γ) : Exec (Vals t O) :=
  fs.get e.label (xs.select e.values)

def Exit.eval (exit : Exit L Γ O) (fs : Entries t O L) (xs : Vals t Γ) : Exec (Vals t O) :=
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

inductive CFG (t : Target) (O : Ctx) : List Ctx → Type where
  | nil : CFG t O []
  | cons (code : Block t I Y) (exit : Exit L Y O) (tail : CFG t O L) : CFG t O (I :: L)

def CFG.entries : CFG t O L → Entries t O L
  | .nil => .nil
  | .cons code exit tail =>
    let fs := tail.entries
    .cons (fun xs h => do
      let (ys, h') ← code.eval xs h
      exit.eval fs ys h') fs

def CFG.render : CFG t O L → Print (Labels L × String)
  | .nil => pure (.nil, "")
  | .cons (I := I) code exit tail => do
    let label ← fresh "^bb"
    let args ← freshNames I
    let (labels, rest) ← tail.render
    let body ← code.render args "    " (exit.text labels)
    let params := if I.isEmpty then "" else "(" ++ typed args ++ ")"
    return (.cons label labels, "  " ++ label ++ params ++ ":\n" ++ body ++ rest)

structure Func (t : Target) (I O : Ctx) where
  {values : Ctx}
  {labels : List Ctx}
  entry : Block t I values
  exit : Exit labels values O
  blocks : CFG t O labels

def Func.eval (f : Func t I O) (xs : Vals t I) : Exec (Vals t O) := fun h => do
  let (ys, h') ← f.entry.eval xs h
  f.exit.eval f.blocks.entries ys h'

def Vars.all : (Γ : Ctx) → Vars Γ Γ
  | [] => .nil
  | _ :: ts => .cons .here (weaken (all ts))
where
  weaken {Γ Δ : Ctx} {a : Ty} : Vars Γ Δ → Vars (a :: Γ) Δ
    | .nil => .nil
    | .cons v vs => .cons (.there v) (weaken vs)

def Func.single (body : Block t I O) : Func t I O :=
  ⟨body, .ret (Vars.all O), .nil⟩

def resultText (O : Ctx) :=
  match O with
  | [] => ""
  | [a] => " -> " ++ a.text
  | _ => " -> " ++ tuple O

def Func.render (f : Func t I O) (name : String) (internal : Bool) : Print String := do
  let xs ← freshNames I
  let (labels, blocks) ← f.blocks.render
  let entry ← f.entry.render xs "    " (f.exit.text labels)
  let vis := if internal then "private " else ""
  return "  func.func " ++ vis ++ "@" ++ name ++ "(" ++ typed xs ++ ")" ++ resultText O ++
    " {\n" ++ entry ++ blocks ++ "  }\n"

/-- A call carries its typed definition. Each call site gets a fresh private
symbol disjoint from exported identifiers. Callee faults propagate to the caller. -/
def Func.call (f : Func t I O) : Op t I O where
  region := Fin.elim0
  eval xs _ := f.eval xs
  render xs _ _ := do
    let sym ← fresh "callee$"
    let body ← f.render sym true
    modify fun s => {s with functions := body :: s.functions}
    return "func.call @" ++ sym ++ "(" ++ operands xs ++ ") : " ++ tuple I ++ " -> " ++ tuple O

structure Verified (P : Pre t I) (O : Ctx) where
  code : Func t I O
  safe : Safe P code.eval

/-- The exported entry is certified for P. Internal functions are only
reachable through calls whose evaluation is included in that proof. -/
def Verified.emit {P : Pre t I} (f : Verified P O) (name : String)
    (_valid : validName name = true := by decide) : String :=
  let (entry, state) := (f.code.render name false).run {}
  s!"// Required index width: {t.bits}\n" ++ "module {\n" ++ String.join state.functions.reverse ++ entry ++ "}\n"

end
end MLIR.SSA
