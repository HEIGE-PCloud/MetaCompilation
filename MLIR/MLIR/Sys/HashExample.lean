module
public import MLIR.Sys.HashMap
public import MLIR.Sys.Compile

/-! One native entry point for a persistent map over caller-supplied
storage. The ordinary Sys API returns an option from lookup. Here the
caller chooses the fallback to keep the C result a single word. -/
namespace MLIR.Sys.Hash
open MLIR.Sys.Storage
@[expose] public section

def run := sys% (s : Slice, n : UInt32, op : UInt32, key : UInt32, arg : UInt32) do
  if op == 0 then
    call initTable s n
    return 0
  else
    let t := make Table.mk s n
    if op == 1 then
      let ok ← call put t key arg
      if ok then return 1 else return 0
    else
      if op == 2 then
        call erase t key
        return 0
      else
        let result ← call get? t key
        match result with
        | none => return arg
        | some value => return value

def Input (t : Handle) (op : UInt32) (h : Heap) (own : Bool) (m : Map) : Prop :=
  if op = 0 then Ready t.1 t.2 ∧ ∃ f, Raw t.1 h own f
  else Models t h own m

def Outcome (t : Handle) (op key arg : UInt32) (h : Heap) (own : Bool) (m : Map)
    (r : UInt32) (after : Heap) : Prop :=
  if op = 0 then r = 0 ∧ Models t after own (fun _ => none)
  else if op = 1 then
    (r = 1 ∧ Models t after own (update m key (some arg))) ∨
    (r = 0 ∧ after = h ∧ Full t.2 m key)
  else if op = 2 then r = 0 ∧ Models t after own (update m key none)
  else after = h ∧ r = (m key).getD arg

private def runSpec : Contract run Policy.unrestricted where
  pre := fun ρ h _ => ∃ own m, Input (ρ .here, ρ (.there .here)) (ρ (.there (.there .here))) h own m
  post := fun ρ h hist r after events =>
    let t : Handle := (ρ .here, ρ (.there .here))
    let op := ρ (.there (.there .here))
    let key := ρ (.there (.there (.there .here)))
    let arg := ρ (.there (.there (.there (.there .here))))
    Storage.Frame t.1 h after ∧ events = hist ∧
      ∃ own m, Input t op h own m ∧ Outcome t op key arg h own m r after
  correct := by
    rintro ρ h hist ⟨own, m, input⟩
    let key := ρ (.there (.there (.there .here)))
    unfold run Table.mk.sysBuild Program.matchOption
    apply Program.wp_sound
    simp only [Program.wp, Expr.eval, Env.push]
    constructor
    · intro reset
      have reset := of_decide_eq_true reset
      apply (initSpec own _).use
      · simpa only [Input, reset, ite_true] using! input
      rintro table after events ⟨rfl, rep, frame, rfl⟩
      refine ⟨frame, rfl, own, m, input, ?_⟩
      rw [Outcome, ite_eq_left reset]
      exact ⟨rfl, emptyRows, rep, rfl⟩
    intro keep
    have keep := of_decide_eq_false keep
    have live : Models (ρ .here, ρ (.there .here)) h own m := by
      simpa only [Input, keep, ite_false] using input
    constructor
    · intro store
      have store := of_decide_eq_true store
      apply (putSpec m own _).use
      · exact live
      rintro ok after events ⟨frame, rfl, change⟩
      cases ok <;> simp only [Bool.false_eq_true, ite_false, ite_true] at change
      · refine ⟨by simp, fun _ => ⟨frame, rfl, own, m, input, ?_⟩⟩
        rw [Outcome, ite_eq_right keep, ite_eq_left store]
        exact .inr ⟨rfl, change⟩
      · refine ⟨fun _ => ⟨frame, rfl, own, m, input, ?_⟩, by simp⟩
        rw [Outcome, ite_eq_right keep, ite_eq_left store]
        exact .inl ⟨rfl, change⟩
    intro other
    have other := of_decide_eq_false other
    constructor
    · intro del
      have del := of_decide_eq_true del
      apply (eraseSpec m own _).use
      · exact live
      rintro _ after events ⟨changed, frame, rfl⟩
      refine ⟨frame, rfl, own, m, input, ?_⟩
      rw [Outcome, ite_eq_right keep, ite_eq_right other, ite_eq_left del]
      exact ⟨rfl, changed⟩
    intro query
    have query := of_decide_eq_false query
    apply (getSpec m own _).use
    · exact live
    rintro result _ _ ⟨read, rfl, rfl⟩
    change result = Representation.pack (m key) at read
    subst result
    cases e : m key
    · refine .inl ⟨rfl, Storage.Frame.refl _ _, rfl, own, m, input, ?_⟩
      rw [Outcome, ite_eq_right keep, ite_eq_right other, ite_eq_right query]
      unfold key at e
      rw [e]
      exact ⟨rfl, rfl⟩
    · refine .inr ⟨rfl, Storage.Frame.refl _ _, rfl, own, m, input, ?_⟩
      rw [Outcome, ite_eq_right keep, ite_eq_right other, ite_eq_right query]
      unfold key at e
      rw [e]
      exact ⟨rfl, rfl⟩

theorem Input.agree (left : Input t op h own m) (right : Input t op h other m')
    (result : Outcome t op key arg h own m r after) : Outcome t op key arg h other m' r after := by
  by_cases reset : op = 0
  · simp only [Input, Outcome, reset, ite_true] at left right result ⊢
    obtain ⟨_, _, raw⟩ := left
    obtain ⟨_, _, raw'⟩ := right
    rw [← (raw.unique raw').1]
    exact result
  · simp only [Input, reset, ite_false] at left right
    obtain ⟨rfl, rfl⟩ := left.unique right
    exact result

def spec : Contract run Policy.unrestricted where
  pre := fun ρ h _ => ∃ own m, Input (ρ .here, ρ (.there .here)) (ρ (.there (.there .here))) h own m
  post := fun ρ h hist r after events =>
    let t : Handle := (ρ .here, ρ (.there .here))
    let op := ρ (.there (.there .here))
    let key := ρ (.there (.there (.there .here)))
    let arg := ρ (.there (.there (.there (.there .here))))
    Storage.Frame t.1 h after ∧ events = hist ∧
      ∀ own m, Input t op h own m → Outcome t op key arg h own m r after
  correct := by
    intro ρ h hist pre
    apply runSpec.use pre
    rintro r after events ⟨frame, same, own, m, input, result⟩
    exact ⟨frame, same, fun _ _ other => input.agree other result⟩

end
end MLIR.Sys.Hash
