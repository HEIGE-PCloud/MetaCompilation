module

public import Sys.Derive
public import Sys.IntSyntax
public meta import Sys.Integer
public import Sys.TailRec
public import Sys.Recursion
public meta import Lean.Parser.Do
meta import Lean

/-! Reuse Lean's do parser. Interpret the syntax here, before term elaboration.
Only source variables and the constructors below can appear at runtime. -/
open MetaCompilation.Runtime

namespace Sys
open Lean Parser.Term

@[expose] public section
/-- A source binding that already has the desired runtime type. -/
class LoopBinding (Γ : List Ty) (t : Ty) where
  ref : Var Γ t

instance : LoopBinding (t :: Γ) t := ⟨.here⟩
instance (priority := low) [x : LoopBinding Γ t] : LoopBinding (s :: Γ) t := ⟨.there x.ref⟩

/-- An inactive loop answer is never observed. For storage handles, use
an existing variable. This requires neither allocation nor a null value. -/
class LoopSlot (Γ : List Ty) (t : Ty) where
  term : Expr Γ t

instance [p : Representation.Padding t] : LoopSlot Γ t := ⟨p.term⟩
instance (priority := low) [x : LoopBinding Γ t] : LoopSlot Γ t := ⟨.var x.ref⟩
instance (priority := low) [x : LoopSlot Γ a] [y : LoopSlot Γ b] :
    LoopSlot Γ (.prod a b) := ⟨.pair x.term y.term⟩

end

private meta def intKind? (ty : Ident) : MacroM (Option (IntKind × Term)) := do
  match ty.getId with
    | `UInt8 => return some (.u8, ← `(IntKind.u8))
    | `UInt16 => return some (.u16, ← `(IntKind.u16))
    | `UInt64 => return some (.u64, ← `(IntKind.u64))
    | `Int8 => return some (.i8, ← `(IntKind.i8))
    | `Int16 => return some (.i16, ← `(IntKind.i16))
    | `Int32 => return some (.i32, ← `(IntKind.i32))
    | `Int64 => return some (.i64, ← `(IntKind.i64))
    | _ => return none

private meta def sourceType (ty : Term) : MacroM Term := do
  unless ty.raw.isIdent do return ← `(reprTy $ty)
  if let some (_, k) ← intKind? ⟨ty.raw⟩ then return ← `(Ty.int $k)
  match ty.raw.getId with
  | `UInt32 => `(Ty.u32)
  | `Window => `(Ty.window false)
  | `WindowMut => `(Ty.window true)
  | `Slice => `(Ty.slice)
  | `Cell => `(Ty.cell)
  | `Bool => `(Ty.bool)
  | `Unit => `(Ty.unit)
  | _ => `(reprTy $ty)

private meta def refAt (i : Nat) : MacroM Term := do
  let mut v ← `(Var.here)
  for _ in [:i] do v ← `(Var.there $v)
  return v

private meta def variableRef (ctx : List Name) (id : Ident) : MacroM Term := do
  let some i := ctx.idxOf? id.getId | Macro.throwErrorAt id "unknown sys variable"
  refAt i

private meta def intLiteral (ty : Ident) (n : Int) : MacroM Term := do
  if ty.getId == `UInt32 then
    unless 0 ≤ n && n < 2^32 do Macro.throwErrorAt ty "sys literal must fit in UInt32"
    return ← `(Expr.const $(quote n.toNat))
  let some (k, kind) ← intKind? ty | Macro.throwErrorAt ty "expected a Sys integer type"
  unless k.contains n do Macro.throwErrorAt ty s!"sys literal must fit in {ty.getId}"
  let raw := (n % 2^k.bits).toNat
  `(Expr.integer $kind (BitVec.ofNat _ $(quote raw)))

private meta partial def expression (ctx : List Name) (e : Term) : MacroM Term := do
  if let `($op:ident $id:ident $args:term*) := e then
    if op.getId == `make || op.getId == `field then
      let suffix := if op.getId == `make then `sysBuild else `sysField
      let builder := mkIdentFrom id (id.getId ++ suffix)
      let xs ← args.mapM (expression ctx)
      return ← `($builder $xs*)
    if op.getId == `none && args.isEmpty then
      return ← `(Expr.noneE $(← sourceType id))
    if args.size == 1 then
      if op.getId == `intCast then
        return ← `(sys_arith% Numeric.cast $(← sourceType id) $(← expression ctx args[0]!))
      if op.getId == `inl then return ← `(Expr.inl $(← sourceType id) $(← expression ctx args[0]!))
      if op.getId == `inr then return ← `(Expr.inr $(← sourceType id) $(← expression ctx args[0]!))
  if let `($op:ident $x:term) := e then
    match op.getId with
    | `fst => return ← `(Expr.fst $(← expression ctx x))
    | `snd => return ← `(Expr.snd $(← expression ctx x))
    | `some => return ← `(Expr.someE $(← expression ctx x))
    | _ => pure ()
  match e with
  | `(($x, $y)) => `(Expr.pair $(← expression ctx x) $(← expression ctx y))
  | `($x:ident) =>
    if ctx.contains x.getId then return ← `(Expr.var $(← variableRef ctx x))
    match x.getId with
    | `true => `(Expr.bool true)
    | `false => `(Expr.bool false)
    | _ => Macro.throwErrorAt x "unknown sys variable"
  | `($n:num) =>
    unless n.getNat < 2^32 do Macro.throwErrorAt n "sys literal must fit in UInt32"
    `(Expr.const $n)
  | `(($n:num : $ty:ident)) => intLiteral ty n.getNat
  | `((-$n:num : $ty:ident)) => intLiteral ty (-Int.ofNat n.getNat)
  | `(()) => `(Expr.unit)
  | `(($x)) => expression ctx x
  | `(!$x) => `(Expr.negate $(← expression ctx x))
  | `($x && $y) => `(Expr.logic .and $(← expression ctx x) $(← expression ctx y))
  | `($x || $y) => `(Expr.logic .or $(← expression ctx x) $(← expression ctx y))
  | `($x ^^ $y) => `(Expr.logic .xor $(← expression ctx x) $(← expression ctx y))
  | `(-$x) => `(sys_arith% Numeric.neg $(← expression ctx x))
  | `(~~~$x) => `(sys_arith% Numeric.complement $(← expression ctx x))
  | `($x <<< $y) => `(sys_arith% Numeric.shift true $(← expression ctx x) $(← expression ctx y))
  | `($x >>> $y) => `(sys_arith% Numeric.shift false $(← expression ctx x) $(← expression ctx y))
  | `($x &&& $y) => `(sys_arith% Numeric.op IntOp.band $(← expression ctx x) $(← expression ctx y))
  | `($x ||| $y) => `(sys_arith% Numeric.op IntOp.bor $(← expression ctx x) $(← expression ctx y))
  | `($x ^^^ $y) => `(sys_arith% Numeric.op IntOp.bxor $(← expression ctx x) $(← expression ctx y))
  | `($x - $y) => `(sys_arith% Numeric.op IntOp.sub $(← expression ctx x) $(← expression ctx y))
  | `($x == $y) => `(sys_arith% ScalarEq.eq $(← expression ctx x) $(← expression ctx y))
  | `($x != $y) | `($x ≠ $y) =>
    `(Expr.negate (sys_arith% ScalarEq.eq $(← expression ctx x) $(← expression ctx y)))
  | `($x > $y) => `(sys_arith% Numeric.cmp false $(← expression ctx y) $(← expression ctx x))
  | `($x <= $y) =>
    `(Expr.negate (sys_arith% Numeric.cmp false $(← expression ctx y) $(← expression ctx x)))
  | `($x >= $y) =>
    `(Expr.negate (sys_arith% Numeric.cmp false $(← expression ctx x) $(← expression ctx y)))
  | `($x < $y) => `(sys_arith% Numeric.cmp false $(← expression ctx x) $(← expression ctx y))
  | `($x + $y) => `(sys_arith% Numeric.op IntOp.add $(← expression ctx x) $(← expression ctx y))
  | `($x * $y) => `(sys_arith% Numeric.op IntOp.mul $(← expression ctx x) $(← expression ctx y))
  | _ => Macro.throwErrorAt e "unsupported sys expression"

-- Resolve the receiver against local Sys bindings. The suffix denotes
-- either a primitive or a named Program in scope, including a qualified
-- name such as v.Handle.append. No Lean field notation is elaborated.
private meta def methodTerm (ctx : List Name) (e : Term) : MacroM Term := do
  let (id, args) ← match e with
    | `($name:ident $args:term*) => pure (name, args)
    | `($name:ident) => pure (name, #[])
    | _ => return e
  let root := id.getId.getRoot
  unless id.getId != root && ctx.contains root do return e
  let recv := mkIdentFrom id root
  let name := id.getId.replacePrefix root .anonymous
  let op := mkIdentFrom id name (canonical := true)
  match name with
  | `width | `length | `read | `release | `free | `peek | `get | `write | `checkedDiv | `checkedRem
  | `set | `poke | `borrow | `borrowMut | `reborrow | `narrow => `($op $recv $args*)
  | _ => `($(mkIdent `call) $op $recv $args*)

-- Evaluate pure computed arguments once in source order. Each anonymous
-- binding shifts earlier slots by one, including parameters reused later.
-- Named arguments need no temporary, preserving direct calls and loan paths.
private meta def withArgs (ctx : List Name) (args : Array Term)
    (build : Term → MacroM Term) : MacroM Term := do
  let mut temps : Array Term := #[]
  let mut slots : Array (Nat → Nat) := #[]
  for arg in args do
    if arg.raw.isIdent && ctx.contains arg.raw.getId then
      let i := ctx.idxOf arg.raw.getId
      slots := slots.push fun count => count + i
    else
      let k := temps.size
      temps := temps.push (← expression (List.replicate k .anonymous ++ ctx) arg)
      slots := slots.push fun count => count - (k + 1)
  let mut vs ← `(Args.nil)
  for slot in slots.reverse do
    vs ← `(Args.cons $(← refAt (slot temps.size)) $vs)
  let mut code ← build vs
  for value in temps.reverse do
    code ← `(Program.bind (Program.ret $value) $code)
  return code

private meta def actionTerm (ctx : List Name) (e : Term) : MacroM Term := do
  let e ← methodTerm ctx e
  if let `($op:ident $callee:ident $args:term*) := e then
    if op.getId == `call then
      return ← withArgs ctx args (fun vs => `(Program.call $callee $vs))
  if let `($op:ident $args:term*) := e then
    if op.getId == `recur then
      return ← withArgs ctx args (fun vs => `(Program.selfCall $vs))
    if op.getId == `dot4 then
      return ← withArgs ctx args (fun vs => `(Program.dot4 $vs))
  if let `($op:ident $decl:ident $x:term $y:term) := e then
    if op.getId == `foreign then
      return ← `(Program.foreign $decl $(← expression ctx x) $(← expression ctx y))
  match e with
  | `($f:ident) =>
    if f.getId == `alloc then return ← `(Program.alloc)
  | `($f:ident $x:term) =>
    match f.getId with
    | `width => return ← `(Program.width $(← expression ctx x))
    | `length => return ← `(Program.length $(← expression ctx x))
    | `read => return ← `(Program.read $(← expression ctx x))
    | `allocSlice => return ← `(Program.allocSlice $(← expression ctx x))
    | `release => return ← `(Program.release $(← expression ctx x))
    | `free => return ← `(Program.free $(← expression ctx x))
    | _ => pure ()
  | `($f:ident $x:term $y:term) =>
    match f.getId with
    | `peek => return ← `(Program.peek $(← expression ctx x) $(← expression ctx y))
    | `get => return ← `(Program.get $(← expression ctx x) $(← expression ctx y))
    | `write => return ← `(Program.write $(← expression ctx x) $(← expression ctx y))
    | `checkedRem => return ← `(sys_arith% Numeric.division true $(← expression ctx x) $(← expression ctx y))
    | `checkedDiv => return ← `(sys_arith% Numeric.division false $(← expression ctx x) $(← expression ctx y))
    | _ => pure ()
  | `($f:ident $s:term $i:term $x:term) =>
    let op ← match f.getId with
      | `atomicOr => `(Program.rmw Atomic.fetchOr)
      | `atomicSwap => `(Program.rmw Atomic.exchange)
      | `set => `(Program.set)
      | `poke => `(Program.poke)
      | `borrow => `(Program.borrow false)
      | `borrowMut => `(Program.borrow true)
      | `reborrow => `(Program.reborrow true)
      | `narrow => `(Program.reborrow false)
      | _ => Macro.throwErrorAt f "unsupported sys action"
    return ← `($op $(← expression ctx s) $(← expression ctx i) $(← expression ctx x))
  | _ => pure ()
  Macro.throwErrorAt e "unsupported sys action"

/-- Reassignment introduces a fresh binder of the original type. -/
public abbrev Program.assign (_ : Var Γ a) (rhs : Program Γ a δ)
    (next : Program (a :: Γ) b δ) : Program Γ b δ := .bind rhs next

private meta structure Local where
  name : Name
  slot : Nat
  writable : Bool

private meta abbrev Scope := List Local
private meta abbrev Fallthrough := Scope → MacroM Term

private meta def Scope.push (s : Scope) (name : Name) (writable := false) : Scope :=
  ⟨name, s.length, writable⟩ :: s

private meta def Scope.names (s : Scope) := s.map (·.name)

-- An expression-valued subprogram has its own return and mutation scope.
private meta def Scope.freeze (s : Scope) : Scope := s.map fun x => {x with writable := false}

private meta def Scope.leave (s : Scope) (outer : Scope) : Scope :=
  s.map fun x => if x.slot < outer.length then x else {x with name := .anonymous, writable := false}

private meta def Scope.mutableNames (s : Scope) : List Name :=
  s.names.eraseDups.filter fun n => (s.find? (·.name == n)).any (·.writable)

private meta def Scope.assign (s : Scope) (id : Ident) : MacroM Scope := do
  let some x := s.find? (·.name == id.getId) | Macro.throwErrorAt id "unknown sys variable"
  unless x.writable do Macro.throwErrorAt id "expected a mutable sys local in this block"
  return x :: s

private meta def pack (terms : List Term) : MacroM Term := do
  let mut out := none
  for e in terms.reverse do
    out ← match out with
      | none => pure (some e)
      | some rest => pure (some (← `(Expr.pair $e $rest)))
  return out.getD (← `(Expr.unit))

private meta def bundle (s : Scope) (names : List Name) : MacroM Term := do
  pack (← names.mapM fun name => do `(Expr.var $(← variableRef s.names (mkIdent name))))

-- Extract a loop or branch result once, retaining the original local slots.
private meta def unpack (s : Scope) (names : List Name) (next : Fallthrough) (depth := 0)
    (headers := 0) (declare := false) : MacroM Term := do
  let mut locals := s
  let mut projections := #[]
  for name in names, i in [:names.length] do
    let v ← refAt (i + depth)
    let mut e ← `(Expr.var $v)
    for _ in [:headers] do e ← `(Expr.snd $e)
    for _ in [:i] do e ← `(Expr.snd $e)
    if i + 1 < names.length then e ← `(Expr.fst $e)
    projections := projections.push e
    locals ← if declare then pure (locals.push name) else locals.assign (mkIdent name)
  let mut code ← next locals
  for e in projections.reverse do code ← `(Program.bind (Program.ret $e) $code)
  return code

-- A nested loop intercepts break and continue. Return escapes every loop
-- up to the enclosing program, unless it belongs to a separate let RHS.
private meta inductive Jump where
  | ret | stop | skip
  deriving BEq

private meta partial def exits (allPaths : Bool) (kind : Option Jump) (seq : DoSeq) : Bool :=
  (Parser.Term.getDoElems seq).any fun stmt =>
    match stmt with
    | `(doElem| for $_:ident in $_:term do $body:doSeq)
    | `(doElem| while $_:doIfProp decreasing $_:term do $body:doSeq) =>
      !allPaths && (kind.isNone || kind == some .ret) && exits false (some .ret) body
    | `(doElem| return $_:term) => kind.isNone || kind == some .ret
    | `(doElem| break) => kind.isNone || kind == some .stop
    | `(doElem| continue) => kind.isNone || kind == some .skip
    | `(doElem| if $_:doIfProp then $l:doSeq else $r:doSeq) =>
      if allPaths then exits true kind l && exits true kind r else exits false kind l || exits false kind r
    | `(doElem| if $_:doIfProp then $l:doSeq) => !allPaths && exits false kind l
    | `(doElem| match $_:term with $alts:matchAlt*) =>
      let check := fun alt => exits allPaths kind ⟨alt.raw[3]⟩
      if allPaths then alts.all check else alts.any check
    | _ => false

/-- A branch with early returns receives the continuation on fallthrough.
Otherwise carry mutable values through a single typed branch result. -/
private meta def joinPlan (s : Scope) (next : Option Fallthrough) (arms : Array DoSeq)
    (hasElse hasRest : Bool) : MacroM (Option Fallthrough × (Term → MacroM Term)) := do
  let some k := next | return (none, pure)
  if hasRest && hasElse && arms.all (exits true none) then
    if arms.all (exits true (some .ret)) then Macro.throwError "sys return must be last"
    Macro.throwError "unreachable statement after loop jump"
  if arms.any (exits false none) then
    return (some fun inner => k (inner.leave s), pure)
  let vars := s.mutableNames
  if vars.isEmpty && hasElse then
    return (none, fun branch => do `(Program.bind $branch $(← k (s.push .anonymous))))
  let yieldVars := fun (inner : Scope) => do
    `(Program.ret $(← bundle (inner.leave s) vars))
  return (some yieldVars, fun branch => do
    `(Program.bind $branch $(← unpack (s.push .anonymous) vars k)))

private meta inductive LoopSource where
  | range (id : Name) (count : Term)
  | slice (id : Name) (value : Term)
  | guarded (test measure : Term)

private meta def loopSource (stmt : DoElem) : MacroM LoopSource := do
  match stmt with
  | `(doElem| for $id:ident in $range:term do $_:doSeq) =>
    match range with
    | `([:$n]) | `([0:$n]) => return .range id.getId n
    | `($_:ident) => return .slice id.getId range
    | _ => Macro.throwErrorAt range "expected a sys slice or a zero-based range"
  | `(doElem| while $cond:doIfProp decreasing $m:term do $_:doSeq) =>
    unless cond.raw[0].isNone do Macro.throwErrorAt cond "named sys conditions are unsupported"
    return .guarded ⟨cond.raw[1]⟩ m
  | _ => Macro.throwErrorAt stmt "expected a sys loop"

private meta structure LoopExit where
  leave : Bool → Fallthrough
  answer : Scope → Term → MacroM Term

private meta def finishReturn (loopExit : Option LoopExit) (s : Scope) (value : Term) : MacroM Term :=
  match loopExit with
  | none => `(Program.ret $value)
  | some k => k.answer s value

private meta structure Recursion where
  params : List Name
  measure : Term

-- The packed arguments are the oldest binding of the step. Recover
-- the original parameter slots even if a local shadows a parameter.
private meta def recursiveReturn (recursion : Recursion) (exit : Option LoopExit)
    (s : Scope) (x : Term) : MacroM Term := do
  let names := recursion.params
  if let `($op:ident $args:term*) := x then
    if op.getId == `recur then
      unless args.size == names.length do
        Macro.throwErrorAt x "expected one argument per sys parameter"
      let packed ← pack (← args.mapM (expression s.names)).toList
      let resume ← unpack (s.push .anonymous) names (fun fresh => do
        let original := List.replicate (fresh.length - names.length - 1) Name.anonymous ++
          names.reverse ++ [.anonymous]
        let old ← expression original recursion.measure
        let next ← expression fresh.names recursion.measure
        let args ← refAt (names.length + 1)
        let value ← `(Expr.pair (Expr.bool false) (Expr.pair LoopSlot.term (Expr.var $args)))
        let result ← finishReturn exit (fresh.push .anonymous) value
        `(Program.bind (Program.check true (Expr.lt $next $old)) $result)) (declare := true)
      return ← `(Program.bind (Program.ret $packed) $resume)
  let ans ← expression s.names x
  let args ← refAt (s.length - 1)
  finishReturn exit s (← `(Expr.pair (Expr.bool true) (Expr.pair $ans (Expr.var $args))))

private meta partial def bodyTerm (recursion : Option Recursion) (s : Scope) (flow : Option Fallthrough)
    (loopExit : Option LoopExit) : List DoElem → MacroM Term
  | [] => match flow with
    | none => Macro.throwError "expected a final sys action or return"
    | some k => k s
  | stmt :: rest => do
    let ctx := s.names
    let last := rest.isEmpty && flow.isNone
    let next : Option Fallthrough := if last then none else some fun inner => bodyTerm recursion inner flow loopExit rest
    let sequence := fun (step : Term) => do
      if last then return step
      `(Program.bind $step $(← bodyTerm recursion (s.push .anonymous) flow loopExit rest))
    let bindLocal := fun (id : Ident) (writable : Bool) (step : Term) => do
      `(Program.bind $step $(← bodyTerm recursion (s.push id.getId writable) flow loopExit rest))
    let assign := fun (id : Ident) (rhs : Term) => do
      let scope ← s.assign id
      `(Program.assign $(← variableRef ctx id) $rhs $(← bodyTerm recursion scope flow loopExit rest))
    match stmt with
    | `(doElem| assert $test:term) =>
      sequence (← `(Program.check true $(← expression ctx test)))
    | `(doElem| do $inner:doSeq) =>
      sequence (← bodyTerm none s.freeze none none (Parser.Term.getDoElems inner).toList)
    | `(doElem| while $_:doIfProp do $_:doSeq) =>
      Macro.throwErrorAt stmt "sys while needs a decreasing UInt32 measure"
    | `(doElem| for $_:ident in $_:term do $body:doSeq)
    | `(doElem| while $_:doIfProp decreasing $_:term do $body:doSeq) =>
      let src ← loopSource stmt
      let guarded := match src with | .guarded .. => true | _ => false
      let hasBreak := guarded || exits false (some .stop) body
      let hasReturn := exits false (some .ret) body
      let withStop := hasBreak || hasReturn
      -- Only loops with both kinds of exit need a separate return tag.
      let tagged := hasReturn && hasBreak
      let headers := withStop.toNat + hasReturn.toNat + tagged.toNat
      let bound? ← match src with
        | .range _ n | .guarded _ n => pure (some (← expression ctx n))
        | .slice .. => pure none
      let vars := s.mutableNames
      let outer := if bound?.isSome then s else s.push .anonymous
      let iter := (outer.push .anonymous).push .anonymous
      let carry := fun (stop : Bool) (result : Option Term) (inner : Scope) => do
        let mut vals ← bundle (inner.leave s) vars
        if hasReturn then
          let answer := result.getD (← `(LoopSlot.term))
          vals ← if vars.isEmpty then pure answer else `(Expr.pair $answer $vals)
          if tagged then vals ← `(Expr.pair (Expr.bool $(quote result.isSome)) $vals)
        if withStop then `(Expr.pair (Expr.bool $(quote stop)) $vals) else pure vals
      let exit : LoopExit := {
        leave := fun stop inner => do `(Program.ret $(← carry stop none inner))
        answer := fun inner val => do `(Program.ret $(← carry true (some val) inner))
      }
      let inside ← unpack iter vars (fun inner => do
        let stmts := (Parser.Term.getDoElems body).toList
        match src with
        | .guarded test measure =>
          -- On fallthrough and continue, compare the updated locals to
          -- their values at body entry. Ignore any shadowing declarations.
          let progress := fun (stop : Bool) (out : Scope) => do
            if stop then return ← exit.leave true out
            let old ← expression (List.replicate (out.length - inner.length) .anonymous ++ inner.names) measure
            let new ← expression (out.leave s).names measure
            let check ← `(Program.check true (Expr.lt $new $old))
            `(Program.bind $check $(← exit.leave false (out.push .anonymous)))
          let code ← bodyTerm recursion inner (some (progress false)) (some {exit with leave := progress}) stmts
          `(Program.branch $(← expression inner.names test) $code $(← exit.leave true inner))
        | .range id _ =>
          let locals := inner.map fun x =>
            if x.slot == outer.length + 1 then {x with name := id} else x
          bodyTerm recursion locals (some (exit.leave false)) (some exit) stmts
        | .slice id range =>
          let mut v ← `(Var.here)
          for _ in vars do v ← `(Var.there $v)
          -- Slice iteration snapshots the descriptor at loop entry.
          let src ← expression (List.replicate (vars.length + 2) .anonymous ++ outer.names) range
          let code ← bodyTerm recursion (inner.push id) (some (exit.leave false)) (some exit) stmts
          `(Program.bind (Program.get $src (Expr.var $v)) $code)) 1 headers
      -- A stopped iteration preserves the bundle and performs no further
      -- body effects, including the implicit load in slice iteration.
      let inside ← if withStop then do
        let state ← `(Expr.var (Var.there Var.here))
        `(Program.branch (Expr.fst $state) (Program.ret $state) $inside)
      else pure inside
      let count := bound?.getD (← `(Expr.var Var.here))
      let init ← carry false none outer
      let resume : Fallthrough := next.getD (fun _ => `(Program.ret Expr.unit))
      let after ← match src with
        | .guarded test _ =>
          -- Reaching the initial measure is not permission to truncate
          -- a loop. Unless we broke, the guard must now be false.
          unpack (outer.push .anonymous) vars (fun out => do
            let mut state ← `(Var.here)
            for _ in vars do state ← `(Var.there $state)
            let check ← `(Program.branch (Expr.fst (Expr.var $state)) (Program.ret Expr.unit)
              (Program.check false $(← expression out.names test)))
            `(Program.bind $check $(← resume (out.push .anonymous)))) 0 headers
        | _ =>
          if next.isNone then `(Program.ret Expr.unit)
          else unpack (outer.push .anonymous) vars resume 0 headers
      let after ← if hasReturn then do
        let state ← `(Expr.var Var.here)
        let state ← if tagged then `(Expr.snd $state) else pure state
        let payload ← `(Expr.snd $state)
        let value ← if vars.isEmpty then pure payload else `(Expr.fst $payload)
        let done ← finishReturn loopExit (outer.push .anonymous) value
        `(Program.branch (Expr.fst $state) $done $after)
      else pure after
      let loop ← `(Program.bind (Program.fold $count $init $inside) $after)
      if let .slice _ range := src then
        return ← `(Program.bind (Program.length $(← expression ctx range)) $loop)
      return loop
    | `(doElem| $f:ident $count:term $init:term fun $i:ident $acc:ident => do $body:doSeq) =>
      unless f.getId == `fold do Macro.throwErrorAt f "unsupported sys action"
      if i.getId == acc.getId then Macro.throwErrorAt acc "duplicate sys loop binder"
      let scope := (s.freeze.push acc.getId).push i.getId
      let inner ← bodyTerm none scope none none (Parser.Term.getDoElems body).toList
      sequence (← `(Program.fold $(← expression ctx count) $(← expression ctx init) $inner))
    | `(doElem| match $x:term with $alts:matchAlt*) =>
      let (armFlow, finish) ← joinPlan s next (alts.map fun alt => ⟨alt.raw[3]⟩) true (!rest.isEmpty)
      let request := match x with
        | `($op:ident $n:term) => if op.getId == `tryAlloc then some n else none
        | _ => none
      let value ← expression ctx (request.getD x)
      let mut owner : Option Name := none
      let mut arms := #[]
      let mut labels := #[]
      for alt in alts do
        let `(matchAltExpr| | $pat:term => $seq) := alt
          | Macro.throwErrorAt alt "expected a single sys constructor pattern"
        let (c, args) ← match pat with
          | `($c:ident $args:ident*) => pure (c, args)
          | `($c:ident) => pure (c, #[])
          | _ => Macro.throwErrorAt pat "expected a sys constructor with variable binders"
        let name := c.getId
        if labels.contains name then Macro.throwErrorAt c "duplicate sys match arm"
        labels := labels.push name
        let ns := name.getPrefix
        if owner.isSome && owner != some ns then Macro.throwErrorAt c "mixed sys constructors"
        owner := some ns
        let vars := args.toList.map (·.getId)
        unless vars.Nodup do Macro.throwErrorAt pat "duplicate sys pattern binder"
        let inner := vars.foldl (fun scope name => scope.push name) (if ns.isAnonymous then s else s.push .anonymous)
        let code ← bodyTerm recursion inner armFlow loopExit (Parser.Term.getDoElems ⟨seq.raw⟩).toList
        if ns.isAnonymous then
          unless vars.length == (if name == `none then 0 else 1) do
            Macro.throwErrorAt pat "wrong sys pattern arity"
          arms := arms.push code
        else
          let arm := mkIdentFrom c (Name.mkSimple ("arm_" ++ name.getString!))
          let arg ← `(namedArgument| ($arm:ident := Arm.binders $(quote vars.length) $code))
          arms := arms.push ⟨arg.raw⟩
      if request.isSome then
        let ([`none, `some], [l, r]) := (labels.toList, arms.toList)
          | Macro.throwErrorAt x "expected none and some for tryAlloc"
        return ← finish (← `(Program.attempt $value $r $l))
      let branch ← match labels.toList, arms.toList with
        | [`none, `some], [l, r] => `(Program.matchOption $value $l $r)
        | [`inl, `inr], [l, r] => `(Program.matchSum $value $l $r)
        | _, _ =>
          let some ns := owner | Macro.throwErrorAt stmt "empty sys match"
          if ns.isAnonymous then Macro.throwErrorAt stmt "expected none/some, inl/inr or qualified constructors"
          let cases := mkIdentFrom stmt (ns ++ `sysMatch)
          `($cases $value $arms*)
      finish branch
    | `(doElem| if $cond:doIfProp then $yes:doSeq $[else $no:doSeq]?) =>
      unless cond.raw[0].isNone do Macro.throwErrorAt cond "named sys conditions are unsupported"
      let test ← expression ctx ⟨cond.raw[1]⟩
      let (armFlow, finish) ← joinPlan s next (#[yes] ++ no.toArray) no.isSome (!rest.isEmpty)
      let left ← bodyTerm recursion s armFlow loopExit (Parser.Term.getDoElems yes).toList
      let right ← match no, armFlow with
        | some alt, _ => bodyTerm recursion s armFlow loopExit (Parser.Term.getDoElems alt).toList
        | none, some k => k s
        | none, none => `(Program.ret Expr.unit)
      finish (← `(Program.branch $test $left $right))
    | `(doElem| break) | `(doElem| continue) =>
      let some exit := loopExit | Macro.throwErrorAt stmt "expected a sys loop"
      unless rest.isEmpty do Macro.throwErrorAt stmt "unreachable statement after loop jump"
      let stop := match stmt with | `(doElem| break) => true | _ => false
      exit.leave stop s
    | `(doElem| return $x:term) =>
      unless rest.isEmpty do Macro.throwErrorAt stmt "sys return must be last"
      match recursion with
      | some f => recursiveReturn f loopExit s x
      | none => finishReturn loopExit s (← expression ctx x)
    | `(doElem| let mut $id:ident ← $act:doElem) =>
      bindLocal id true (← bodyTerm none s.freeze none none [act])
    | `(doElem| let mut $id:ident := $rhs:term) =>
      bindLocal id true (← `(Program.ret $(← expression ctx rhs)))
    | `(doElem| let $id:ident ← $act:doElem) =>
      bindLocal id false (← bodyTerm none s.freeze none none [act])
    | `(doElem| let $id:ident := $rhs:term) =>
      bindLocal id false (← `(Program.ret $(← expression ctx rhs)))
    | `(doElem| $id:ident := $rhs:term) =>
      assign id (← `(Program.ret $(← expression ctx rhs)))
    | `(doElem| $id:ident ← $act:doElem) =>
      assign id (← bodyTerm none s.freeze none none [act])
    | `(doElem| $act:term) => sequence (← actionTerm ctx act)
    | _ => Macro.throwErrorAt stmt "unsupported sys statement"

macro "sys% " "(" args:(ident " : " term),* ")" measure:(group(" decreasing " term:arg))?
    frames:(group(" recursion_depth " num " : " term:arg))? " do " body:doSeq : term => do
  let mut names := #[]
  let mut types := #[]
  for arg in args.getElems do
    let id := arg.raw[0].getId
    if names.contains id then Macro.throwErrorAt arg "duplicate sys argument"
    names := names.push id
    types := types.push (← sourceType ⟨arg.raw[2]⟩)
  let scope := names.toList.reverse.foldl (fun (s : Scope) name => s.push name) []
  let stmts := (Parser.Term.getDoElems body).toList
  if let some clause := frames then
    if measure.isSome then Macro.throwErrorAt clause "choose either decreasing or recursion_depth"
    let depth : Term := ⟨clause.raw[1]⟩
    let result ← sourceType ⟨clause.raw[3]⟩
    let code ← bodyTerm none scope none none stmts
    return ← `(show Program [$types,*] $result from Program.recFun $depth $code)
  let code ← match measure with
    | none => bodyTerm none scope none none stmts
    | some clause => do
      let m : Term := ⟨clause.raw[1]⟩
      if names.isEmpty then Macro.throwErrorAt m "expected parameters for sys recursion"
      let bound ← expression scope.names m
      let start ← bundle scope names.toList
      let step ← unpack (Scope.push [] .anonymous) names.toList (fun inner =>
        bodyTerm (some ⟨names.toList, m⟩) inner
          (some fun _ => Macro.throwError "every recursive path must return") none stmts)
        (declare := true)
      `(Program.tailRec $bound $start $step)
  `(show Program [$types,*] _ from $code)

end Sys
