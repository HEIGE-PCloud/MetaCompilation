module
public import Sys.Data
public meta import Lean

/-! Derive the data isomorphism from declaration metadata. We only inspect
constructor signatures. No function body is an input to this translation. -/
open MetaCompilation.Runtime

namespace Sys
open Lean Elab Command Parser.Term
meta section

private def nest (args : Array Term) (empty : Term) (combine : Term → Term → CommandElabM Term) :
    CommandElabM Term := do
  let some last := args.back? | return empty
  args.pop.foldrM combine last

private def inject (i n : Nat) (x : Term) : CommandElabM Term := do
  let mut out := x
  if i + 1 < n then out ← `(Sum.inl $out)
  for _ in [:i] do out ← `(Sum.inr $out)
  return out

private def fieldsOf (ctor : Name) : CommandElabM (Array Term) := do
  let info ← getConstInfoCtor ctor
  liftTermElabM <| Meta.forallTelescope info.type fun xs _ =>
    xs.mapM fun x => do
      let decl ← x.fvarId!.getDecl
      unless decl.binderInfo.isExplicit && !decl.type.hasFVar && !(← Meta.isProp decl.type) do
        throwError "Sys requires explicit, independent data fields in {ctor}"
      PrettyPrinter.delab decl.type

private def projection (e : Term) (j n : Nat) (sys : Bool) : CommandElabM Term := do
  let mut tail := e
  for _ in [:j] do
    tail ← if sys then `(Sys.Expr.snd $tail) else `(Prod.snd $tail)
  if j+1 == n then return tail
  if sys then `(Sys.Expr.fst $tail) else `(Prod.fst $tail)

private def builderLaw (ctor : Name) (types : Array Term) (ctx : Ident)
    (vars : Array Ident) (inputs : Array Term) : CommandElabM Unit := do
  let law := mkIdent (`_root_ ++ privateToUserName ctor ++ `sysBuild_eval)
  let build := mkCIdent (ctor ++ `sysBuild)
  let c := mkCIdent ctor
  let models := (Array.range types.size).map fun j => mkIdent (Name.mkSimple s!"model{j}")
  let ρ := mkIdent `ρ
  let mut premises := #[]
  for arg in vars, x in models do
    premises := premises.push (← `(bracketedBinder| (_ : Sys.Expr.eval $ρ $arg = Representation.pack $x)))
  elabCommand (← `(
    theorem $law {$ctx : List Ty} ($ρ : Env $ctx) $[($vars : $inputs)]* $[($models : $types)]*
        $premises:bracketedBinder* :
        Sys.Expr.eval $ρ ($build $vars*) = Representation.pack ($c $models*) := by
      simp only [$build:term, Sys.Expr.inl, Sys.Expr.inr, Sys.Expr.eval,
        Representation.Padding.eval, *] <;> rfl))

private def fieldLaw (ty : Ident) (name : Name) (ctx : Ident) : CommandElabM Unit := do
  let law := mkIdent (`_root_ ++ privateToUserName name ++ `sysField_eval)
  let get := mkCIdent (name ++ `sysField)
  let field := mkCIdent name
  elabCommand (← `(
    theorem $law {$ctx : List Ty} (ρ : Env $ctx) (e : Sys.Expr $ctx (reprTy $ty))
        (x : $ty) (h : Sys.Expr.eval ρ e = Representation.pack x) :
        Sys.Expr.eval ρ ($get e) = Representation.pack ($field x) := by
      simp only [$get:term, Sys.Expr.eval, h] <;> rfl))

private def builders (ind : InductiveVal) (fields : Array (Array Term))
    (payloads : Array Term) : CommandElabM Unit := do
  let ty := mkCIdent ind.name
  let ctx := mkIdent `Γ
  let result := mkIdent `result
  let scope := mkIdent `scope
  let scrut := mkIdent `scrut
  let mut arms := #[]
  let mut bodies := #[]
  let mut tests := #[]
  let mut rest : Term := scrut
  let n := ind.ctors.length
  for ctor in ind.ctors, types in fields, i in [:n] do
    let vars := (Array.range types.size).map fun j => mkIdent (Name.mkSimple s!"field{j}")
    let mut expr ← nest (vars.map fun v => (v : Term)) (← `(Sys.Expr.unit))
      fun x y => `(Sys.Expr.pair $x $y)
    if i+1 < n then
      let rhs ← nest (payloads.extract (i+1) n) (← `(Unit)) fun l r => `(Sum $l $r)
      expr ← `(Sys.Expr.inl (reprTy $rhs) $expr)
    for j in [:i] do
      expr ← `(Sys.Expr.inr (reprTy $(payloads[i-1-j]!)) $expr)
    let buildId := mkIdent (`_root_ ++ privateToUserName ctor ++ `sysBuild)
    let inputs ← types.mapM fun t => `(Sys.Expr $ctx (reprTy $t))
    elabCommand (← `(
      @[expose] def $buildId {$ctx : List Ty} $[($vars : $inputs)]* :
          Sys.Expr $ctx (reprTy $ty) := $expr))
    builderLaw ctor types ctx vars inputs
    if isStructure (← getEnv) ind.name then
      for field in getStructureFields (← getEnv) ind.name, j in [:types.size] do
        let getter := mkIdent (`_root_ ++ privateToUserName ind.name ++ field ++ `sysField)
        let proj ← projection scrut j types.size true
        elabCommand (← `(
          @[expose] def $getter {$ctx : List Ty} ($scrut : Sys.Expr $ctx (reprTy $ty)) :
              Sys.Expr $ctx (reprTy $(types[j]!)) := $proj))
        fieldLaw ty (ind.name ++ field) ctx
    let arm := mkIdent (Name.mkSimple ("arm_" ++ ctor.getString!))
    let mut env ← `(reprTy $(payloads[i]!) :: $ctx)
    for t in types do env ← `(reprTy $t :: $env)
    arms := arms.push (← `(bracketedBinder| ($arm : Arm $env $result $(quote types.size) $scope)))
    let mut body ← `(Arm.body $arm)
    for j in (Array.range types.size).reverse do
      let mut v ← `(Var.here)
      for _ in [:j] do v ← `(Var.there $v)
      let proj ← projection (← `(Sys.Expr.var $v)) j types.size true
      body ← `(Program.bind (Program.ret $proj) $body)
    let mut payload := rest
    if i+1 < n then
      tests := tests.push (← `(Sys.Expr.fst $rest))
      payload ← `(Sys.Expr.fst (Sys.Expr.snd $rest))
      rest ← `(Sys.Expr.snd (Sys.Expr.snd $rest))
    bodies := bodies.push (← `(Program.bind (Program.ret $payload) $body))
  let mut tree := bodies.back!
  for j in (Array.range tests.size).reverse do
    tree ← `(Program.switch $(tests[j]!) $(bodies[j]!) $tree)
  let matchId := mkIdent (`_root_ ++ privateToUserName ind.name ++ `sysMatch)
  elabCommand (← `(
    @[expose] def $matchId {$ctx : List Ty} {$result : Ty} {$scope : RecScope}
        ($scrut : Sys.Expr $ctx (reprTy $ty)) $arms:bracketedBinder* : Program $ctx $result $scope :=
      $tree))
  let run := mkCIdent (ind.name ++ `sysMatch)
  let names := ind.ctors.toArray.map fun c => mkIdent (Name.mkSimple ("arm_" ++ c.getString!))
  for ctor in ind.ctors, types in fields, payload in payloads, arm in names do
    let law := mkIdent (`_root_ ++ privateToUserName ctor ++ `sysMatch_denote)
    let c := mkCIdent ctor
    let ρ := mkIdent `ρ
    let vars := (Array.range types.size).map fun j => mkIdent (Name.mkSimple s!"model{j}")
    let data ← nest (vars.map fun v => (v : Term)) (← `(())) fun x y => `(($x, $y))
    let mut env ← `(Env.push (t := reprTy $payload) $ρ (Representation.pack $data))
    for t in types, arg in vars do
      env ← `(Env.push (t := reprTy $t) $env (Representation.pack $arg))
    elabCommand (← `(
      theorem $law {$ctx : List Ty} {$result : Ty} {$scope : RecScope} ($ρ : Env $ctx)
          ($scrut : Sys.Expr $ctx (reprTy $ty)) $arms:bracketedBinder* $[($vars : $types)]*
          (h : Sys.Expr.eval $ρ $scrut = Representation.pack ($c $vars*))
          {self : RecMeaning $scope} :
          Program.denote $ρ ($run $scrut $names*) self = Program.denote $env (Arm.body $arm) self := by
        simp only [$run:term, Program.denote, Sys.Expr.eval, h, pure_bind] <;> rfl))

private def deriveRepresentation (declNames : Array Name) : CommandElabM Bool := do
  for name in declNames do
    let ind ← getConstInfoInduct name
    unless ind.levelParams.isEmpty && ind.numParams == 0 && ind.numIndices == 0 &&
        !ind.isRec && !ind.ctors.isEmpty && ind.type.isType do
      throwError "Sys requires a nonrecursive, nonempty, monomorphic data type in Type"
    let ty := mkCIdent name
    let mut fields := #[]
    let mut payloads := #[]
    let mut pack := #[]
    let mut unpack := #[]
    for ctor in ind.ctors, i in [:ind.ctors.length] do
      let types ← fieldsOf ctor
      fields := fields.push types
      let vars : Array Term := (Array.range types.size).map fun j => mkIdent (Name.mkSimple s!"field{j}")
      let c := mkCIdent ctor
      let payload ← nest types (← `(Unit)) fun x y => `(Prod $x $y)
      payloads := payloads.push payload
      let data ← nest vars (← `(())) fun x y => `(($x, $y))
      let value ← inject i ind.ctors.length data
      let pat ← inject i ind.ctors.length (← `(payload))
      let args ← (Array.range vars.size).mapM fun j => do
        projection (← `(payload)) j vars.size false
      pack := pack.push (← `(matchAltExpr| | $c $vars* => $value))
      unpack := unpack.push (← `(matchAltExpr| | $pat => $c $args*))
    let rep ← nest payloads (← `(Unit)) fun x y => `(Sum $x $y)
    elabCommand (← `(
      @[reducible] instance : Representation $ty :=
        Representation.iso (inferInstanceAs (Representation $rep))
          (fun x => match x with $pack:matchAlt*)
          (fun y => match y with $unpack:matchAlt*)
          (by intro x; cases x <;> rfl)
          (by intro y; repeat' first | rfl | cases ‹_ ⊕ _›)))
    builders ind fields payloads
  return true

end
meta initialize registerDerivingHandler ``Representation deriveRepresentation
end Sys
