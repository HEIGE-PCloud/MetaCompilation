module
public import MLIR.Semantics

namespace MLIR
@[expose] public section

/-- One indivisible read-modify-write. Both operations return the old
value and use acquire-release ordering. -/
inductive Atomic where
  | fetchOr
  | exchange

namespace Atomic

def update (kind : Atomic) (old arg : Word) : Word :=
  match kind with
  | .fetchOr => old ||| arg
  | .exchange => arg

def mnemonic : Atomic → String
  | .fetchOr => "ori"
  | .exchange => "assign"

end Atomic
end
end MLIR
