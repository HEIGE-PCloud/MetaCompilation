module

public import Sys.Function
public import Sys.Storage
public import Sys.Automation

/-! In-place traversal with a statically chosen, verified word function.
Specialization uses the typed callback. Its Lean model stays in the proof. -/
open MetaCompilation.Runtime

namespace Sys.Slice
@[expose] public section

def mapInPlace (fn : PureFn UInt32 UInt32) :=
  let transform := fn.program
  sys% (s : Slice) do
    let n ← length s
    for i in [:n] do
      let x ← get s i
      let y ← call transform x
      set s i y

def mappedPrefix (f : UInt32 → UInt32) (xs : List UInt32) (i : Nat) :=
  (xs.take i).map f ++ xs.drop i

theorem mappedPrefix_step {xs : List UInt32} (f : UInt32 → UInt32)
    (hi : i < xs.length) (bound : i < (mappedPrefix f xs i).length) :
    (mappedPrefix f xs i).set i (f (mappedPrefix f xs i)[i]) = mappedPrefix f xs (i + 1) := by
  have len : ((xs.take i).map f).length = i := by simp [Nat.min_eq_left (Nat.le_of_lt hi)]
  unfold mappedPrefix at *
  have value : ((xs.take i).map f ++ xs.drop i)[i] = xs[i] := by
    rw [List.getElem_append_right (Nat.le_of_eq len), List.getElem_drop]
    simp only [len, Nat.sub_self, Nat.add_zero]
  rw [value, List.set_append_right _ _ (Nat.le_of_eq len), len, Nat.sub_self,
    List.drop_eq_getElem_cons hi, List.take_succ_eq_append_getElem hi]
  simp only [List.set_cons_zero, List.map_append, List.map_cons, List.map_nil,
    List.append_assoc, List.cons_append, List.nil_append]

/-- The original slice remains live, initialized and owned by the same
party. All other heap entries and the request history are unchanged. -/
def mapSpec (fn : PureFn UInt32 UInt32) (p : Policy) : Contract (mapInPlace fn) p where
  pre := fun ρ h _ => ∃ xs, (ρ .here).Models h xs
  post := fun ρ h hist _ after events =>
    events = hist ∧ Storage.Frame (ρ .here) h after ∧
    after[(ρ .here).base.id]?.join.map Buffer.owned = h[(ρ .here).base.id]?.join.map Buffer.owned ∧
    ∀ xs, (ρ .here).Models h xs → (ρ .here).Models after (xs.map fn.model)
  correct := by
    rintro ρ h hist ⟨xs, input⟩
    let s := ρ .here
    unfold mapInPlace
    sys_wp
    sys_slice input
    sys_loop (fun i _ heap events =>
      events = hist ∧ Storage.Frame s h heap ∧
      heap[s.base.id]?.join.map Buffer.owned = h[s.base.id]?.join.map Buffer.owned ∧
      s.Models heap (mappedPrefix fn.model xs i))
    · exact ⟨rfl, .refl _ _, rfl, by simpa [mappedPrefix] using input⟩
    · rintro i hi _ heap _ ⟨rfl, frame, owned, current⟩
      have fit : (UInt32.ofNat i).toNat = i := UInt32.toNat_ofNat_of_lt (Nat.lt_trans hi s.size.toNat_lt)
      have bound : i < (mappedPrefix fn.model xs i).length := by rwa [← current.size_eq]
      sys_wp
      refine ⟨_, _, current.loadAt i bound, ?_⟩
      apply (fn.spec (mappedPrefix fn.model xs i)[i] p).use
      · rfl
      rintro _ _ _ ⟨rfl, rfl, rfl⟩
      obtain ⟨after, ok, updated, size, same, other⟩ :=
        current.store (UInt32.ofNat i) (fn.model (mappedPrefix fn.model xs i)[i]) (by rwa [fit])
      rw [fit, mappedPrefix_step _ (by rwa [← input.size_eq]) bound] at updated
      exact ⟨after, ok, rfl, frame.trans ⟨size, other⟩, same.trans owned, updated⟩
    · rintro _ after _ ⟨rfl, frame, owned, done⟩
      refine ⟨rfl, frame, owned, ?_⟩
      intro ys model
      cases input.unique model
      simpa [mappedPrefix, input.size_eq] using done

end
end Sys.Slice
