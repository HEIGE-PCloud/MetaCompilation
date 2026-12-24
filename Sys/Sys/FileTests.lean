module
import Sys.File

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

end Sys.File.Tests
