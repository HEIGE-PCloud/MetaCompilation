module

public import Sys.Slice

open MetaCompilation.Runtime

namespace Sys.Slice
@[expose] public section

variable {s t : Slice} {h h' : Heap} {xs : List UInt32}

/-- Transfer an initialized model past an update to another allocation. -/
theorem Models.frame (rep : s.Models h xs)
    (keep : ∀ j, t.base.id ≠ j → h'[j]? = h[j]?) (apart : t.base.id ≠ s.base.id) :
    s.Models h' xs := by
  unfold Models at *
  rwa [keep _ apart]

theorem Models.rmw (rep : s.Models h xs) (kind : Atomic) (i arg : UInt32)
    (hi : i.toNat < xs.length) :
    ∃ after, s.rmw kind i arg h = .ok (xs[i.toNat], after) ∧
      s.Models after (xs.set i.toNat (.ofBitVec (kind.update xs[i.toNat].toBitVec arg.toBitVec))) ∧
      ∀ j, s.base.id ≠ j → after[j]? = h[j]? := by
  obtain ⟨after, store, model, _, _, keep⟩ :=
    rep.store i (.ofBitVec (kind.update xs[i.toNat].toBitVec arg.toBitVec)) hi
  refine ⟨after, ?_, model, keep⟩
  simp [Slice.rmw, rep.load i hi, store, Bind.bind, Except.bind, Pure.pure, Except.pure]

/-- An acquire-release OR with zero reads the current value without
changing the logical contents. -/
theorem Models.probe (rep : s.Models h xs) (i : UInt32) (hi : i.toNat < xs.length) :
    ∃ after, s.rmw .fetchOr i 0 h = .ok (xs[i.toNat], after) ∧ s.Models after xs ∧
      ∀ j, s.base.id ≠ j → after[j]? = h[j]? := by
  simpa [Atomic.update, List.set_getElem_self hi] using rep.rmw .fetchOr i 0 hi

theorem Models.exchange (rep : s.Models h xs) (i x : UInt32) (hi : i.toNat < xs.length) :
    ∃ after, s.rmw .exchange i x h = .ok (xs[i.toNat], after) ∧ s.Models after (xs.set i.toNat x) ∧
      ∀ j, s.base.id ≠ j → after[j]? = h[j]? := by
  simpa [Atomic.update] using rep.rmw .exchange i x hi

end
end Sys.Slice
