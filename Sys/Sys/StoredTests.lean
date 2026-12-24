module
import Sys.StoredExample
import Sys.ByteAccess

open MetaCompilation.Runtime

namespace Sys.StoredExample

inductive Command where
  | stop
  | set (i x : UInt32)
  deriving Representation

example : (WordLayout.ofType Command).width = 3 := rfl
example : (WordLayout.ofType (Entry × Entry)).width = 8 := rfl
example : (WordLayout.ofType Unit).width = 0 := rfl

example : ¬ Nonempty (WordLayout (reprTy Slice)) := by
  rintro ⟨l⟩
  cases l

example : ¬ Nonempty (WordLayout (reprTy (Entry × Cell))) := by
  rintro ⟨l⟩
  cases l with
  | pair _ right => cases right

example : ¬ Nonempty (WordLayout (reprTy Window)) := by
  rintro ⟨l⟩
  cases l

example : ¬ WordLayout.flag.Encoded true (fun _ => some 2) 0 := by
  unfold WordLayout.Encoded
  decide

example : ¬ layout.Holds ⟨⟨0⟩, 4⟩ 4294967295 x h := by
  intro bad
  have lt : (4294967295 : UInt32).toNat + 4 ≤ (4 : UInt32).toNat := bad.1
  contradiction

example : ¬ layout.Holds ⟨⟨0⟩, 4⟩ 1 x h := by
  intro bad
  have lt : (1 : UInt32).toNat + 4 ≤ (4 : UInt32).toNat := bad.1
  contradiction

example : (WordLayout.ofType (Int8 × UInt16 × Int32 × UInt32 × Int64 × UInt64)).width = 8 := rfl
example : (WordLayout.ofType (Option Int64)).width = 3 := rfl

-- A signed byte occupies a canonically sign-extended slot.
example : (WordLayout.ofType Int8).Encoded (Representation.pack (-1 : Int8))
    (fun _ => some 0xffffffff) 0 := rfl
example : (WordLayout.ofType Unit).FitsAt s 0 := Nat.zero_le _

example : ¬ (WordLayout.ofType Int8).Encoded (Representation.pack (-1 : Int8))
    (fun _ => some 0xff) 0 := by
  change ¬ some (255 : Word) = some 0xffffffff
  decide

example : samples.FitsAt ⟨⟨0⟩, 12⟩ 1 := by
  change 1 * 6 + 6 ≤ 12
  decide
example : ¬ samples.FitsAt ⟨⟨0⟩, 11⟩ 1 := by
  change ¬ 1 * 6 + 6 ≤ 11
  decide

-- The raw offset wraps to zero. This cannot satisfy a certified access.
example : samples.offset 0x80000000 = 0 := rfl
example : ¬ samples.FitsAt ⟨⟨0⟩, 12⟩ 0x80000000 := by
  change ¬ 2147483648 * 6 + 6 ≤ 12
  decide

example : ¬ samples.Elements ⟨⟨0⟩, 5⟩ h [x] := by
  intro ok
  have no : 1 * 6 ≤ 5 := ok.space
  contradiction

end Sys.StoredExample
