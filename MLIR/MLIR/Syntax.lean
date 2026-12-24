module

public import MLIR.IR
meta import Lean

/-! Named SSA syntax elaborates into the same intrinsically typed blocks as the
constructor API. There is no separate untyped IR to validate or serialize. -/
open MetaCompilation.Runtime

namespace MLIR
open Lean

declare_syntax_cat mlirOp
syntax ident num : mlirOp
syntax ident ident ident : mlirOp

declare_syntax_cat mlirBody
syntax "return " ident : mlirBody
syntax "let " ident " := " mlirOp ";" mlirBody : mlirBody
syntax "memref.store " ident "," ident "[" ident "]" ";" mlirBody : mlirBody
syntax "memref.dealloc " ident ";" mlirBody : mlirBody
syntax "if " ident " then " "{" mlirBody "}" " else " "{" mlirBody "}" : mlirBody

private meta def resolve (vars : List Name) (id : Ident) : MacroM Term := do
  let some i := vars.idxOf? id.getId | Macro.throwErrorAt id "unknown SSA value"
  let mut v ← `(Var.here)
  for _ in [:i] do v ← `(Var.there $v)
  return v

private meta def opTerm (vars : List Name) (op : TSyntax `mlirOp) : MacroM Term := do
  match op with
  | `(mlirOp| $f:ident $n:num) =>
    unless n.getNat < 2^32 do Macro.throwErrorAt n "literal must fit in UInt32"
    match f.getId with
    | `const => `(Op.const $n)
    | `index => `(Op.index $n)
    | `alloc => `(Op.alloc $n)
    | _ => Macro.throwErrorAt f "expected const, index or alloc"
  | `(mlirOp| $f:ident $x:ident $y:ident) =>
    let a ← resolve vars x
    let b ← resolve vars y
    match f.getId with
    | `add => `(Op.add $a $b)
    | `divu => `(Op.divu $a $b)
    | `ult => `(Op.ult $a $b)
    | `load => `(Op.load $a $b)
    | _ => Macro.throwErrorAt f "expected add, divu, ult or load"
  | _ => Macro.throwUnsupported

private meta partial def bodyTerm (vars : List Name) (body : TSyntax `mlirBody) : MacroM Term := do
  match body with
  | `(mlirBody| return $x:ident) => `(Block.ret $(← resolve vars x))
  | `(mlirBody| let $x:ident := $op:mlirOp; $rest:mlirBody) =>
    if x.getId ∈ vars then Macro.throwErrorAt x "duplicate SSA value"
    `(Block.letE $(← opTerm vars op) $(← bodyTerm (x.getId :: vars) rest))
  | `(mlirBody| memref.store $x:ident, $a:ident[$i:ident]; $rest:mlirBody) =>
    `(Block.store $(← resolve vars x) $(← resolve vars a) $(← resolve vars i)
      $(← bodyTerm vars rest))
  | `(mlirBody| memref.dealloc $a:ident; $rest:mlirBody) =>
    `(Block.dealloc $(← resolve vars a) $(← bodyTerm vars rest))
  | `(mlirBody| if $c:ident then { $yes:mlirBody } else { $no:mlirBody }) =>
    `(Block.branch $(← resolve vars c) $(← bodyTerm vars yes) $(← bodyTerm vars no))
  | _ => Macro.throwUnsupported

macro "mlir% " "(" args:(ident " : " term),* ")" " {" body:mlirBody "}" : term => do
  let mut vars := #[]
  let mut tys := #[]
  for arg in args.getElems do
    let id := arg.raw[0].getId
    if vars.contains id then Macro.throwErrorAt arg "duplicate SSA argument"
    vars := vars.push id
    tys := tys.push (⟨arg.raw[2]⟩ : Term)
  `(show Block [$tys,*] from $(← bodyTerm vars.toList body))

end MLIR
