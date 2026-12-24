module
public import MLIR.Sys.Stored
public import MLIR.Sys.Compile

namespace MLIR.Sys.StoredExample
open MLIR.Sys.Storage
@[expose] public section

structure Entry where
  key : UInt32
  enabled : Bool
  value : Option UInt32
  deriving Representation

def layout := WordLayout.ofType Entry
example : layout.width = 4 := rfl

def run :=
  let writeEntry := layout.store
  let readEntry := layout.load
  sys% (s : Slice, i : UInt32, key : UInt32, x : UInt32) do
    let value ← if x == 0 then return none UInt32 else return some x
    let entry := make Entry.mk key (key < x) value
    call writeEntry s i entry
    let stored ← call readEntry s i
    let k := field Entry.key stored
    let payload := field Entry.value stored
    match payload with
    | none => return k
    | some y => return k + y

def model (key x : UInt32) : Entry := ⟨key, decide (key < x), if x = 0 then none else some x⟩

def spec (p : Policy) : Contract run p where
  pre := fun ρ h _ => (ρ (.there .here)).toNat + 4 ≤ (ρ .here).size.toNat ∧
    ∃ own f, Raw (ρ .here) h own f
  post := fun ρ h hist y after events =>
    let key := ρ (.there (.there .here))
    let x := ρ (.there (.there (.there .here)))
    y = key + x ∧ events = hist ∧
      ∀ own f, Raw (ρ .here) h own f →
        layout.Updated (ρ .here) (ρ (.there .here)) (Representation.pack (model key x)) h after own f
  correct := by
    rintro ρ h hist ⟨space, own, f, raw⟩
    unfold run
    apply Program.wp_sound
    simp only [Program.wp, Expr.eval]
    constructor <;> intro branch
    all_goals
      apply (layout.storeSpec own f p).use
      · exact ⟨space, raw⟩
      rintro _ after _ ⟨written, rfl⟩
      apply (layout.loadSpec _ p).use
      · exact written.holds space
      rintro _ _ _ ⟨rfl, rfl, rfl⟩
    · left
      refine ⟨rfl, ?_⟩
      have zero := of_decide_eq_true branch
      refine ⟨?_, ?_, ?_⟩
      · change ρ (.there (.there .here)) = ρ (.there (.there .here)) + ρ (.there (.there (.there .here)))
        rw [zero, UInt32.add_zero]
      · rfl
      · intro other g same
        obtain ⟨rfl, rfl⟩ := raw.unique same
        unfold model
        rw [ite_eq_left zero]
        exact written
    · right
      refine ⟨rfl, ?_⟩
      have nz := of_decide_eq_false branch
      refine ⟨rfl, rfl, ?_⟩
      intro other g same
      obtain ⟨rfl, rfl⟩ := raw.unique same
      unfold model
      rw [ite_eq_right nz]
      exact written

def compiled (t : SSA.Target) := compile t (spec (allocator t)).certify

end
end MLIR.Sys.StoredExample
