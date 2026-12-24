module

public import Sys.Strided

/-! M5. Split one allocation into disjoint even and odd positions,
call the same strided updater twice, then reassemble the logical list. -/
open MetaCompilation.Runtime

namespace Sys.Sep
open View
@[expose] public section

def full (s : Slice) : View := ⟨s, 0, 1, s.size⟩
def values (xs : List UInt32) (i : Nat) := xs[i]?.getD 0

theorem full_contains (s : Slice) (l : Location) :
    (full s).contains l ↔ l.base = s.base ∧ l.index < s.size.toNat := by
  rcases l with ⟨r, j⟩
  simp [contains, loc, pos, full]
  grind

theorem full_loc (s : Slice) (i : Nat) : (full s).loc i = ⟨s.base, i⟩ := by
  simp [loc, full, pos]

theorem partition (s : Slice) (owned : Bool) (xs : Nat → UInt32)
    (apart : (evens s).Disjoint (odds s)) :
    (full s).cells owned xs =
      ((evens s).cells owned (fun i => xs (i * 2))).sep
        ((odds s).cells owned (fun i => xs (1 + i * 2))) := by
  apply Assertion.ext
  · apply Permission.ext <;> intro l <;> exact (full_contains s l).trans (cover s l).symm
  intro h
  constructor
  · intro ok
    apply borrow apart
    · refine ⟨by change 0 < 2; decide, ?_⟩
      intro i hi
      rw [even_count] at hi
      have e := ok.2 (i * 2) (by change i * 2 < s.size.toNat; omega)
      rw [full_loc] at e
      simpa [loc, pos, evens, full] using e
    · refine ⟨by change 0 < 2; decide, ?_⟩
      intro i hi
      rw [odd_count] at hi
      have e := ok.2 (1 + i * 2) (by change 1 + i * 2 < s.size.toNat; omega)
      rw [full_loc] at e
      exact e
  · rintro ⟨_, even, odd⟩
    refine ⟨by change 0 < 1; decide, ?_⟩
    intro j hj
    change j < s.size.toNat at hj
    rw [full_loc]
    by_cases isEven : j % 2 = 0
    · have e := even.2 (j / 2) (by rw [even_count]; omega)
      simp [loc, pos, evens] at e
      rw [show j / 2 * 2 = j by omega] at e
      exact e
    · have e := odd.2 (j / 2) (by rw [odd_count]; omega)
      change observe h ⟨s.base, 1 + j / 2 * 2⟩ =
        some ⟨s.size, owned, some (xs (1 + j / 2 * 2)).toBitVec⟩ at e
      rw [show 1 + j / 2 * 2 = j by omega] at e
      exact e

theorem from_list (rep : s.Models h xs) :
    ∃ owned, ((full s).cells owned (values xs)).holds h := by
  obtain ⟨len, b, live, size, init⟩ := rep
  refine ⟨b.owned, ?_, ?_⟩
  · change 0 < 1; decide
  intro i hi
  change i < s.size.toNat at hi
  have bound : i < xs.length := by omega
  rw [full_loc]
  simp [observe, full, live, size, hi, init i bound, values, List.getElem?_eq_getElem bound]

theorem to_list (s : Slice) (xs : List UInt32) (len : s.size.toNat = xs.length)
    (nonempty : 0 < s.size.toNat) (ok : ((full s).cells owned (values xs)).holds h) :
    s.Models h xs := by
  have atIndex (j : Nat) (hj : j < xs.length) :
      observe h ⟨s.base, j⟩ = some ⟨s.size, owned, some xs[j].toBitVec⟩ := by
    have e := ok.2 j (by change j < s.size.toNat; omega)
    simpa [full_loc, full, values, List.getElem?_eq_getElem hj, loc, pos] using e
  have atZero := atIndex 0 (by omega)
  have first : (point .exclusive s 0 owned (some xs[0].toBitVec)).holds h :=
    point_iff.mpr atZero
  obtain ⟨b, found, size, _, _, _⟩ := point_live first
  refine ⟨len, b, found, size, ?_⟩
  intro j hj
  have eq := atIndex j hj
  have bound : j < s.size.toNat := by omega
  simp [observe, found, size, bound] at eq
  exact eq.2

def addParity := sys% (s : Slice, evenDelta : UInt32, oddDelta : UInt32) do
  let n ← length s
  if n == 0 then
    return ()
  else
    let zero := 0
    let one := 1
    let two := 2
    let oddCount ← checkedDiv n two
    let evenCount := n - oddCount
    call add s zero two evenCount evenDelta
    call add s one two oddCount oddDelta

def adjusted (xs : List UInt32) (a b : UInt32) :=
  xs.mapIdx fun i x => x + if i % 2 = 0 then a else b

theorem adjusted_value (xs : List UInt32) (a b : UInt32) (i : Nat) (hi : i < xs.length) :
    values (adjusted xs a b) i = values xs i + if i % 2 = 0 then a else b := by
  have bound : i < (adjusted xs a b).length := by simpa [adjusted] using hi
  rw [values, values, List.getElem?_eq_getElem bound, List.getElem?_eq_getElem hi]
  simp [adjusted]

theorem recombine {s : Slice} {xs : List UInt32} {a b : UInt32} {owned : Bool}
    (len : s.size.toNat = xs.length)
    (left : ((evens s).cells owned (fun i => values xs (i*2) + a)).holds h)
    (right : ((odds s).cells owned (fun i => values xs (1+i*2) + b)).holds h) :
    ((full s).cells owned (values (adjusted xs a b))).holds h := by
  rw [partition _ _ _ (parity s)]
  apply borrow (parity s)
  · refine ⟨left.1, ?_⟩
    intro i hi
    have eq := left.2 i hi
    rw [even_count] at hi
    simpa only [adjusted_value xs a b (i*2) (by omega), show i*2 % 2 = 0 by omega,
      ite_true] using eq
  · refine ⟨right.1, ?_⟩
    intro i hi
    have eq := right.2 i hi
    rw [odd_count] at hi
    simpa only [adjusted_value xs a b (1+i*2) (by omega),
      ite_eq_right (show ¬ (1+i*2) % 2 = 0 by omega)] using eq

def paritySpec : Contract addParity Policy.unrestricted where
  pre := fun ρ h _ => ∃ xs, (ρ .here).Models h xs
  post := fun ρ h _ _ h' _ => ∀ xs, (ρ .here).Models h xs →
    (ρ .here).Models h' (adjusted xs (ρ (.there .here)) (ρ (.there (.there .here))))
  correct := by
    rintro ρ h hist ⟨xs, rep⟩
    let s := ρ .here
    let a := ρ (.there .here)
    let b := ρ (.there (.there .here))
    unfold addParity
    sys_wp
    sys_slice rep
    constructor
    · intro empty ys initial
      have len := initial.1
      rw [empty] at len
      have eq : ys = [] := List.eq_nil_of_length_eq_zero len.symm
      subst ys
      exact initial
    · intro nonzero
      obtain ⟨owned, allWords⟩ := from_list rep
      have apart := parity s
      rw [partition _ _ _ apart] at allWords
      let even := fun i => values xs (i*2)
      let odd := fun i => values xs (1+i*2)
      have first := (add_rule (evens s) a owned even Policy.unrestricted hist).frame
        ((odds s).cells owned odd) (fun _ _ => disjoint_iff.mp apart)
      apply (first h allWords).mono
      rintro _ mid events ⟨⟨_, newEven, oldOdd⟩, _⟩
      have second := (add_rule (odds s) b owned odd Policy.unrestricted events).frame
        ((evens s).cells owned (fun j => even j + a)) (fun _ _ => disjoint_iff.mp apart.symm)
      apply (second mid (borrow apart.symm oldOdd newEven)).mono
      rintro _ final _ ⟨⟨_, newOdd, evenKept⟩, _⟩ ys initial
      rw [← rep.unique initial]
      have positive : 0 < s.size.toNat := by
        have ne : s.size ≠ 0 := nonzero
        exact Nat.pos_of_ne_zero (fun eq => ne (UInt32.toNat_inj.mp eq))
      exact to_list s _ (by simpa [adjusted] using rep.1) positive
        (recombine rep.1 evenKept newOdd)

end
end Sys.Sep
