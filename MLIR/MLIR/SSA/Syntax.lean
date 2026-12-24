module
public import MLIR.SSA.SCF
meta import Lean

open MetaCompilation.Runtime

namespace MLIR.SSA

/-- Check the number of binders even when the continuation ignores them. -/
@[expose] public def Block.namedLet (n : Nat) (op : Op t I R 0 σ) (args : Vars Γ I)
    (rest : Block t (R ++ Γ) O σ) (_arity : R.length = n) : Block t Γ O σ :=
  .letE op args rest

@[expose] public def Block.namedIf (n : Nat) (c : Var Γ flag) (yes no : Block t Γ R)
    (rest : Block t (R ++ Γ) O) (_arity : R.length = n) : Block t Γ O :=
  .ifE c yes no rest

open Lean

declare_syntax_cat ssaBody
syntax "return " "(" ident,* ")" : ssaBody
syntax "let " "(" ident,* ")" " := " "(" term ")" "(" ident,* ")" ";" ssaBody : ssaBody
syntax "let " "(" ident,* ")" " := " "if " ident " then " "{" ssaBody "}" " else "
  "{" ssaBody "}" ";" ssaBody : ssaBody
syntax "let " "(" ident,* ")" " := " "for " ident " in " ident ":" ident ":" ident
  " with " "(" (ident " := " ident),* ")" "{" ssaBody "}" ";" ssaBody : ssaBody

private meta def extend (vars : List Name) (ids : Array Ident) : MacroM (List Name) := do
  let mut seen := #[]
  for x in ids do
    if x.getId ∈ vars || seen.contains x.getId then Macro.throwErrorAt x "duplicate SSA value"
    seen := seen.push x.getId
  return seen.toList ++ vars

private meta def resolve (vars : List Name) (id : Ident) : MacroM Term := do
  let some i := vars.idxOf? id.getId | Macro.throwErrorAt id "unknown SSA value"
  let mut v ← `(MetaCompilation.Runtime.Var.here)
  for _ in [:i] do v ← `(MetaCompilation.Runtime.Var.there $v)
  return v

private meta def pack (vars : List Name) (ids : Array Ident) : MacroM Term := do
  let args ← ids.mapM (resolve vars)
  `(ᵖ[$args,*])

private meta partial def expandBody (vars : List Name) (body : TSyntax `ssaBody) : MacroM Term := do
  match body with
  | `(ssaBody| return ($xs:ident,*)) => `(Block.ret $(← pack vars xs.getElems))
  | `(ssaBody| let ($ys:ident,*) := ($op:term) ($xs:ident,*); $rest:ssaBody) =>
    let next ← expandBody (← extend vars ys.getElems) rest
    `(Block.namedLet $(quote ys.getElems.size) $op $(← pack vars xs.getElems) $next rfl)
  | `(ssaBody| let ($ys:ident,*) := if $c:ident then { $yes:ssaBody } else { $no:ssaBody }; $rest:ssaBody) =>
    let next ← expandBody (← extend vars ys.getElems) rest
    `(Block.namedIf $(quote ys.getElems.size) $(← resolve vars c)
      $(← expandBody vars yes) $(← expandBody vars no) $next rfl)
  | `(ssaBody| let ($ys:ident,*) := for $i:ident in $lo:ident : $hi:ident : $step:ident
        with ($[$acc:ident := $init:ident],*) { $b:ssaBody }; $rest:ssaBody) =>
    if ys.getElems.size != acc.size then Macro.throwErrorAt body "wrong number of loop results"
    let inner ← expandBody (← extend vars (#[i] ++ acc)) b
    let next ← expandBody (← extend vars ys.getElems) rest
    `(Block.forE $(← resolve vars lo) $(← resolve vars hi) $(← resolve vars step)
      $(← pack vars init) $inner $next)
  | _ => Macro.throwUnsupported

macro "ssa% " "(" args:(ident " : " term),* ")" " {" body:ssaBody "}" : term => do
  let vars ← extend [] (args.getElems.map fun x => ⟨x.raw[0]⟩)
  let tys : Array Term := args.getElems.map fun x => ⟨x.raw[2]⟩
  `(show Block _ [$tys,*] _ _ from $(← expandBody vars body))

end MLIR.SSA
