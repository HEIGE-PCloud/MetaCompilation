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

end Sys.StoredExample
