module

/-! Additional machine integers. The established UInt32 type is also
the element type of slices. Other widths use explicit casts at that boundary.
The bit representation makes wrapping arithmetic independent of the host. -/
namespace Sys
@[expose] public section

inductive IntKind where
  | u8 | u16 | u64 | i8 | i16 | i32 | i64
  deriving DecidableEq, Repr

namespace IntKind

def bits : IntKind → Nat
  | .u8 | .i8 => 8
  | .u16 | .i16 => 16
  | .i32 => 32
  | .u64 | .i64 => 64

def signed : IntKind → Bool
  | .u8 | .u16 | .u64 => false
  | .i8 | .i16 | .i32 | .i64 => true

theorem width (k : IntKind) : 0 < k.bits ∧ k.bits < 2 ^ k.bits := by
  cases k <;> decide

def contains (k : IntKind) (n : Int) : Bool :=
  if k.signed then decide (-(2 ^ (k.bits - 1)) ≤ n ∧ n < 2 ^ (k.bits - 1))
  else decide (0 ≤ n ∧ n < 2 ^ k.bits)

end IntKind

inductive IntOp where
  | add | sub | mul | band | bor | bxor
  deriving DecidableEq

def IntOp.eval (op : IntOp) (x y : BitVec w) : BitVec w :=
  match op with
  | .add => x + y
  | .sub => x - y
  | .mul => x * y
  | .band => x &&& y
  | .bor => x ||| y
  | .bxor => x ^^^ y

/-- Count modulo width, including when a signed count has its high bit set. -/
def IntKind.shift (k : IntKind) (left : Bool) (x y : BitVec k.bits) :=
  let count := y % BitVec.ofNat k.bits k.bits
  if left then x <<< count
  else if k.signed then x.sshiftRight' count else x >>> count

def IntKind.compare (k : IntKind) (equal : Bool) (x y : BitVec k.bits) :=
  if equal then decide (x = y)
  else if k.signed then x.slt y else decide (x.toNat < y.toNat)

/-- Widen using the source sign, truncate by retaining the low bits,
and preserve the bit pattern on a change of signedness alone. -/
def IntKind.resize (k : IntKind) (width : Nat) (x : BitVec k.bits) : BitVec width :=
  if k.signed then x.signExtend width else x.setWidth width

/-- Both signed operations require a representable quotient, even when
only the remainder is requested. -/
abbrev IntKind.divOverflow (k : IntKind) (x y : BitVec k.bits) : Prop :=
  k.signed = true ∧ x = BitVec.intMin k.bits ∧ y = -1

def IntKind.divResult (k : IntKind) (rem : Bool) (x y : BitVec k.bits) :=
  if k.signed then (if rem then x.srem y else x.sdiv y)
  else (if rem then x % y else x / y)

end
end Sys
