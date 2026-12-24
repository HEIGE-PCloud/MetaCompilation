module
public import Sys.Core

/-! A deterministic, memory-free external ABI. The model is a contract
for a linked symbol. It never supplies the body of the emitted function. -/
open MetaCompilation.Runtime
@[expose] public section

abbrev Sys.Library := String → UInt32 → UInt32 → UInt32

/-- Keep the base policy for memory requests. A symbol has one
implementation across all call sites and incoming histories. -/
def MetaCompilation.Runtime.Policy.withLibrary (base : Policy) (lib : Sys.Library) : Policy where
  permits hist q := match q with
    | .foreign name x y => fun reply => reply = lib name x y
    | .allocate n => base.permits hist (.allocate n)
    | .call name args h => base.permits hist (.call name args h)
  fallback hist q := match q with
    | .foreign name x y => ⟨lib name x y, rfl⟩
    | .allocate n => base.fallback hist (.allocate n)
    | .call name args h => base.fallback hist (.call name args h)

namespace Sys

structure Foreign where
  name : String
  valid : validName name = true := by decide
  model : UInt32 → UInt32 → Option UInt32

def Foreign.symbol (f : Foreign) := importPrefix ++ f.name

def Foreign.invoke (f : Foreign) (x y : UInt32) : Sys UInt32 := do
  let reply ← ask (.foreign f.symbol x y)
  if f.model x y = some reply then return reply
  else atomic fun _ => .error .foreignContract

end Sys
end
