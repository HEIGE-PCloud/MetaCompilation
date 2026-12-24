module
import Sys.Gray

namespace Sys.File.Tests

-- Short writes can cover a chunk or stop partway through.
example : Drain [1, 2, 3] [1, 2, 3] true :=
  .sent 1 (by decide) (by decide) (.sent 2 (by decide) (by decide) .done)

example : Drain [1, 2, 3] [1] false :=
  .sent 1 (by decide) (by decide) .failed

example : ¬ Drain [1, 2, 3] [1] true := by
  intro d
  have := d.correct.2 rfl
  contradiction

example : ¬ Drain [1, 2] [2] false := by
  intro d
  obtain ⟨_, eq⟩ := d.correct.1
  simp at eq

example : replay [] [.openFile .input false, .closeFile .input true] = none := rfl
example : replay [] [.openFile .input true, .transfer true] = none := rfl
example : replay [] [.openFile .input true, .closeFile .input false, .closeFile .input true] = none := rfl
example : replay [] [.openFile .input true, .openFile .output true, .closeFile .input true] = none := rfl
example : replay [] (Session.outputError false).events = some [] := rfl
example : replay [] (Session.opened false false false).events = some [] := rfl
example : (Session.opened true false true).ok = false := rfl
example : (Session.opened true true false).ok = false := rfl
example : (Session.opened true true true).ok = true := rfl

-- The byte count is not a count of pixels. A proof that ignores the
-- pending byte must fail. The actual invariant is Binary.balance.
example : (transform Gray.step none [7]).2.length ≠ 1 := by decide

-- Even when the output starts empty, using only the number of complete
-- pairs loses the information required to prove the next step.
example : ¬ (∀ (xs : Bytes) state (output : Bytes) x, output.length = xs.length / 2 →
    let next := transform Gray.step state [x]
    (output ++ next.2).length = (xs ++ [x]).length / 2) := by
  intro weak
  have impossible := weak [] (some 0) [] 0 rfl
  change 1 = 0 at impossible
  contradiction

example : transform Gray.step none [128, 0, 129, 0, 0x80] = (some 0x80, [0, 1]) := rfl
example : transform Gray.step (some 0x80) [0xff] = (none, [255]) := rfl

example (input : Bytes) :
    (transform Gray.step none input).2.length ≤ input.length := by
  have balance := Binary.balance Gray.pixel input
  unfold Gray.step
  dsimp only at balance
  omega

example : (Session.opened true true true).status false = 3 := rfl
example : (Session.opened true false true).status false = 1 := rfl
example : (Session.opened false true true).status true = 1 := rfl

end Sys.File.Tests
