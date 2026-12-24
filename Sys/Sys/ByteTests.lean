module
import Sys.ByteAccess
import Sys.Optimize
meta import Sys.ByteAccess

open MetaCompilation.Runtime

namespace Sys.ByteAccess.Tests

def heap : Heap := #[some ⟨1, false, fun _ => some 0x12345678⟩]
def args (i : UInt32) : Env [.slice, .u32] :=
  Env.push (t := .slice) (Env.push Env.empty i) ⟨⟨0⟩, 1⟩

example : (load .little).eval Policy.unrestricted.fallback (args 0) heap [] =
    ([], .ok (0x78, heap)) := rfl
example : (load .big).eval Policy.unrestricted.fallback (args 0) heap [] =
    ([], .ok (0x12, heap)) := rfl
example : (load .little).eval Policy.unrestricted.fallback (args 4) heap [] =
    ([], .error .outOfBounds) := rfl
example : (load .big).eval Policy.unrestricted.fallback (args 4294967295) heap [] =
    ([], .error .outOfBounds) := rfl
example : (store .little).eval Policy.unrestricted.fallback
    (Env.push (t := .slice) (Env.push (Env.push Env.empty 19) 0) ⟨⟨0⟩, 1⟩)
    #[some ⟨1, false, fun _ => none⟩] [] = ([], .error .uninitialized) := rfl

def wrapShift := sys% () do return (2147483648 >>> 63) ^^^ (3 &&& 3)
example : wrapShift.optimize .empty = .ret (.const 2) := rfl

end Sys.ByteAccess.Tests
