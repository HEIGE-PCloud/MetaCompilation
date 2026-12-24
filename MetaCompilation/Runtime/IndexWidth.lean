module

/-! Signed index capacity shared by source allocation policies and concrete targets. -/
namespace MetaCompilation.Runtime
@[expose] public section

inductive IndexWidth where
  | p32 | p64
  deriving DecidableEq

def IndexWidth.bits : IndexWidth → Nat
  | .p32 => 32
  | .p64 => 64

def IndexWidth.limit (t : IndexWidth) := 2 ^ (t.bits - 1)

end
end MetaCompilation.Runtime
