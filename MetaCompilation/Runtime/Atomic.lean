module
public import MetaCompilation.Runtime.Basic

namespace MetaCompilation.Runtime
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

end Atomic
end
end MetaCompilation.Runtime
