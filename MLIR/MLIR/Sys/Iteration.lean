module
public import MLIR.Sys.Syntax
public import MLIR.Sys.Compile
public import MLIR.Sys.Automation

/-! Fold two mutable locals, select elements by threshold, and guard a
partial operation with an early return. Arithmetic wraps at 32 bits. -/
namespace MLIR.Sys.Iteration
@[expose] public section

def stats := sys% (s : Slice, limit : UInt32) do
  let mut count := 0
  let mut total := 0
  for x in s do
    if x < limit then
      count := count + 1
      total := total + x
  return (total, count)

def mean := sys% (s : Slice, limit : UInt32) do
  let result ← call stats s limit
  let n := snd result
  if n == 0 then
    return 0
  checkedDiv (fst result) n

def addBelow (limit : UInt32) (acc : UInt32 × UInt32) (x : UInt32) : UInt32 × UInt32 :=
  if x < limit then (acc.1 + x, acc.2 + 1) else acc

def model (limit : UInt32) (xs : List UInt32) := xs.foldl (addBelow limit) (0, 0)

def statsSpec (xs : List UInt32) (p : Policy) : Contract stats p where
  pre := fun ρ h _ => (ρ .here).Models h xs
  post := fun ρ h hist result after events =>
    result = model (ρ (.there .here)) xs ∧ after = h ∧ events = hist
  correct := by
    intro ρ h hist rep
    unfold stats Program.assign
    sys_wp
    sys_slice rep
    sys_loop (fun i acc heap trace =>
      heap = h ∧ trace = hist ∧ acc = model (ρ (.there .here)) (xs.take i))
    · exact ⟨rfl, rfl, rfl⟩
    · rintro i hi _ _ _ ⟨rfl, rfl, rfl⟩
      have index : (UInt32.ofNat i).toNat = i := UInt32.toNat_ofNat_of_lt
        (Nat.lt_trans hi (ρ .here).size.toNat_lt)
      rw [rep.1] at hi
      sys_wp
      refine ⟨_, _, rep.load _ (by rwa [index]), ?_⟩
      rw [List.take_succ_eq_append_getElem hi]
      simp only [index, model, List.foldl_append, List.foldl_cons, List.foldl_nil, addBelow]
      constructor
      · intro small
        change xs[i] < ρ (.there .here) at small
        rw [ite_eq_left small]
        exact ⟨trivial, rfl⟩
      · intro large
        change ρ (.there .here) ≤ xs[i] at large
        rw [ite_eq_right (UInt32.not_lt.mpr large)]
        exact ⟨trivial, rfl⟩
    · rintro acc _ _ ⟨rfl, rfl, rfl⟩
      rw [rep.1, List.take_length]
      exact ⟨rfl, rfl, rfl⟩

def average (result : UInt32 × UInt32) :=
  if result.2 = 0 then 0 else result.1 / result.2

def meanSpec : Contract mean Policy.unrestricted where
  pre := fun ρ h _ => ∃ xs, (ρ .here).Models h xs
  post := fun ρ h hist result after events =>
    after = h ∧ events = hist ∧ ∀ xs, (ρ .here).Models h xs →
      result = average (model (ρ (.there .here)) xs)
  correct := by
    rintro ρ h hist ⟨xs, rep⟩
    unfold mean
    sys_wp
    apply (statsSpec xs _).use
    · exact rep
    rintro _ _ _ ⟨rfl, rfl, rfl⟩
    simp only [Args.eval, Env.push]
    constructor
    · intro zero
      refine ⟨trivial, trivial, ?_⟩
      intro ys other
      rw [← rep.unique other, average, ite_eq_left zero]
    · intro nz
      refine ⟨nz, trivial, trivial, ?_⟩
      intro ys other
      rw [← rep.unique other, average, ite_eq_right nz]

end
end MLIR.Sys.Iteration
