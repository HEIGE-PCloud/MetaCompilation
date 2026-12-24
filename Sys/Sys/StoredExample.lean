module
public import Sys.StoredArray
public import Sys.ABI

open MetaCompilation.Runtime

namespace Sys.StoredExample
open Sys.Storage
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

/-- A timestamp, signed clock correction, fine adjustment and channel tag. -/
structure Sample where
  ticks : UInt64
  correction : Int64
  fine : Int16
  channel : UInt8
  deriving Representation

def samples := WordLayout.ofType Sample
example : samples.width = 6 := rfl

def writeSample (p : Policy) :=
  Contract.snapshots fun cells : Bool × Cells => samples.setAtSpec cells.1 cells.2 p

def readSample :=
  let readRecord := samples.getAt
  sys% (s : Slice, i : UInt32, channel : UInt8) do
    let record ← call readRecord s i
    if field Sample.channel record == channel then
      let ticks := field Sample.ticks record
      let correction := intCast UInt64 (field Sample.correction record)
      let fine := intCast UInt64 (field Sample.fine record)
      return ticks + correction + fine
    else
      return (0 : UInt64)

def Sample.adjusted (x : Sample) (channel : UInt8) : UInt64 :=
  if x.channel = channel then x.ticks + x.correction.toUInt64 + x.fine.toInt64.toUInt64 else 0

def readSpec (x : Sample) (p : Policy) : Contract readSample p where
  pre := fun ρ h _ =>
    samples.FitsAt (ρ .here) (ρ (.there .here)) ∧
    samples.Holds (ρ .here) (samples.offset (ρ (.there .here))) (Representation.pack x) h
  post := fun ρ h hist y after events =>
    y = (x.adjusted (UInt8.ofBitVec (ρ (.there (.there .here))))).toBitVec ∧
    after = h ∧ events = hist
  correct := by
    intro ρ h hist ready
    unfold readSample
    sys_wp
    apply (samples.getAtSpec (Representation.pack x) p).use
    · exact ready
    rintro _ _ _ ⟨rfl, rfl, rfl⟩
    let tag := UInt8.ofBitVec (ρ (.there (.there .here)))
    constructor
    · intro yes
      have same : x.channel = tag := UInt8.toBitVec_inj.mp (of_decide_eq_true yes)
      unfold Sample.adjusted
      rw [ite_eq_left same]
      refine ⟨?_, rfl, rfl⟩
      change x.ticks.toBitVec + x.correction.toBitVec.signExtend 64 + x.fine.toBitVec.signExtend 64 =
        (x.ticks + x.correction.toUInt64 + x.fine.toInt64.toUInt64).toBitVec
      simp
    · intro no
      have diff : x.channel ≠ tag := fun e => (of_decide_eq_false no) (congrArg UInt8.toBitVec e)
      unfold Sample.adjusted
      rw [ite_eq_right diff]
      exact ⟨rfl, rfl, rfl⟩

end
end Sys.StoredExample
