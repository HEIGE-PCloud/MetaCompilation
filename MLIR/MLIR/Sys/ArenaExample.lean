module
public import MLIR.Sys.Arena
public import MLIR.Sys.Compile

namespace MLIR.Sys.Arena
open Storage
@[expose] public section

/-- A scratch region lives just for this call. Test the last word to
exercise the boundary of the reservation. -/
def scratch := sys% (s : Slice, n : UInt32, x : UInt32) do
  let result ← call reserve s n
  match result with
  | none => return 0
  | some r =>
    let last := n - 1
    call set s r last x
    let y ← call get s r last
    call release s r
    return y

def exampleProgram := sys% (s : Slice, n : UInt32, m : UInt32, x : UInt32) do
  call format s
  let one := 1
  let owner ← call reserve s one
  match owner with
  | none => return 0
  | some r =>
    let zero := 0
    call set s r zero x
    let a := x + 1
    let b := x + 2
    let first ← call scratch s n a
    let second ← call scratch s m b
    let old ← call get s r zero
    call release s r
    return old + first * 3 + second

def State.advance (a : State) (next : Nat) : State := {a with next}

theorem Models.restored {a : State} {n x : UInt32} (index : Nat)
    (ok : Models s h own (((a.push n).write (a.cursor.toNat + index) x).pop (a.ticket n))) :
    Models s h own (a.advance (a.next+1)) := by
  obtain ⟨f, raw, head, data⟩ := ok.data
  refine ⟨ok.layout, ok.age, ok.fits, _, raw, head, ?_⟩
  intro i lo hi y eq
  apply data i lo hi
  change i < a.cursor.toNat at hi
  have ne : i ≠ a.cursor.toNat + index := by omega
  simp only [State.pop, State.write, State.push, ne, hi, ite_true, ite_false]
  exact eq

def scratchSpec (a : State) (own : Bool) (p : Policy) : Contract scratch p where
  pre := fun ρ h _ => Models (ρ .here) h own a
  post := fun ρ h hist result after events =>
    Storage.Frame (ρ .here) h after ∧ events = hist ∧
    (∃ next, a.next ≤ next ∧ Models (ρ .here) after own (a.advance next)) ∧
      result = if Space (ρ .here) a (ρ (.there .here)) then ρ (.there (.there .here)) else 0
  correct := by
    intro ρ h hist model
    unfold scratch Program.matchOption
    sys_wp
    apply (reserveSpec a own p).use
    · exact model
    rintro opt h1 _ ⟨frame, rfl, ⟨room, rfl, pushed⟩ | ⟨full, rfl, rfl⟩⟩
    · let n := ρ (.there .here)
      let x := ρ (.there (.there .here))
      let ticket := a.ticket n
      let j : UInt32 := n - 1
      have pos : 0 < n.toNat := Nat.pos_of_ne_zero (fun e => room.1 (UInt32.toNat_inj.mp e))
      have last : j.toNat < n.toNat := by
        rw [show j = n - 1 from rfl, UInt32.toNat_sub_of_le n 1 (UInt32.le_iff_toNat_le.mpr pos)]
        change n.toNat - 1 < n.toNat
        omega
      let updated := (a.push n).write (a.cursor.toNat + j.toNat) x
      refine .inr ⟨rfl, ?_⟩
      apply (setSpec (a.push n) own ticket p).use
      · exact ⟨pushed, .head _, rfl, last⟩
      rintro _ h2 _ ⟨written, changed, rfl⟩
      apply (getSpec updated own ticket x p).use
      · refine ⟨written, .head _, rfl, last, ?_⟩
        exact ite_eq_left rfl
      rintro _ _ _ ⟨rfl, rfl, rfl⟩
      apply (releaseSpec updated own ticket p).use
      · exact ⟨written, ⟨_, rfl⟩, rfl⟩
      rintro _ h3 _ ⟨freed, _, released, rfl⟩
      exact ⟨frame.trans (changed.trans released), rfl,
        ⟨_, Nat.le_succ _, Models.restored j.toNat (n := n) (x := x) freed⟩, (ite_eq_left room).symm⟩
    · exact .inl ⟨rfl, frame, rfl, ⟨_, Nat.le_refl _, model⟩, fun nz cap => False.elim (full ⟨nz, cap⟩)⟩

def expected (s : Slice) (n m x : UInt32) :=
  let first := if n ≠ 0 ∧ 2 + n.toNat ≤ s.size.toNat then x+1 else 0
  let second := if m ≠ 0 ∧ 2 + m.toNat ≤ s.size.toNat then x+2 else 0
  x + first * 3 + second

def exampleSpec : Contract exampleProgram Policy.unrestricted where
  pre := fun ρ h _ => 2 ≤ (ρ .here).size.toNat ∧ ∃ f, Raw (ρ .here) h false f
  post := fun ρ h hist result after events =>
    Storage.Frame (ρ .here) h after ∧ events = hist ∧
    (∃ a, Models (ρ .here) after false a ∧ a.live = []) ∧
    result = expected (ρ .here) (ρ (.there .here)) (ρ (.there (.there .here)))
      (ρ (.there (.there (.there .here))))
  correct := by
    rintro ρ h hist ⟨size, input⟩
    let p := Policy.unrestricted
    let ticket := State.empty.ticket 1
    let x := ρ (.there (.there (.there .here)))
    let saved := (State.empty.push 1).write 1 x
    unfold exampleProgram Program.matchOption
    sys_wp
    apply (formatSpec false p).use
    · exact ⟨show 0 < (ρ .here).size.toNat by omega, input⟩
    rintro _ h0 _ ⟨empty, f0, rfl⟩
    apply (reserveSpec .empty false p).use
    · exact empty
    rintro _ h1 _ ⟨f1, rfl, ⟨_, rfl, live⟩ | ⟨full, _⟩⟩
    · refine .inr ⟨rfl, ?_⟩
      apply (setSpec (.push .empty 1) false ticket p).use
      · exact ⟨live, .head _, rfl, Nat.zero_lt_one⟩
      rintro _ h2 _ ⟨written, f2, rfl⟩
      apply (scratchSpec saved false p).use
      · exact written
      rintro first h3 _ ⟨f3, rfl, ⟨j, _, mid⟩, rfl⟩
      apply (scratchSpec (saved.advance j) false p).use
      · exact mid
      rintro second h4 _ ⟨f4, rfl, ⟨k, _, same⟩, rfl⟩
      let current := saved.advance k
      apply (getSpec current false ticket x p).use
      · exact ⟨same, .head _, rfl, Nat.zero_lt_one, rfl⟩
      rintro _ _ _ ⟨rfl, rfl, rfl⟩
      apply (releaseSpec current false ticket p).use
      · exact ⟨same, ⟨_, rfl⟩, rfl⟩
      rintro _ _ _ ⟨released, _, f5, rfl⟩
      exact ⟨f0.trans (f1.trans (f2.trans (f3.trans (f4.trans f5)))), rfl, ⟨_, released, rfl⟩, rfl⟩
    · exact False.elim (full ⟨show (1 : UInt32) ≠ 0 by decide, size⟩)

end
end MLIR.Sys.Arena
