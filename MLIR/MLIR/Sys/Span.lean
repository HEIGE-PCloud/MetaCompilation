module
public import MLIR.Sys.Syntax
public import MLIR.Sys.Compile
public import MLIR.Sys.Automation

/-! One pass over a slice, carrying a record through a loop and returning
a tagged result. The source proof only refers to a fold over a Lean list. -/
namespace MLIR.Sys.Span
@[expose] public section

structure Bounds where
  low : UInt32
  high : UInt32
  deriving Representation

inductive Report where
  | empty
  | limits (low high : UInt32)
  deriving Representation

def scan := sys% (s : Slice) do
  let n ← length s
  let initial := make Bounds.mk 4294967295 0
  let bounds ← fold n initial fun i acc => do
    let x ← get s i
    let lo := field Bounds.low acc
    let hi := field Bounds.high acc
    let a ← if x < lo then return x else return lo
    let b ← if hi < x then return x else return hi
    return make Bounds.mk a b
  if n == 0 then
    return make Report.empty
  else
    return make Report.limits (field Bounds.low bounds) (field Bounds.high bounds)

def width := sys% (s : Slice) do
  let r ← call scan s
  match r with
  | Report.empty => return none UInt32
  | Report.limits lo hi => return some (hi - lo)

def exampleProgram := sys% (s : Slice, fallback : UInt32) do
  let result ← call width s
  match result with
  | none => return fallback
  | some x => return x

def step (b : Bounds) (x : UInt32) : Bounds :=
  ⟨if x < b.low then x else b.low, if b.high < x then x else b.high⟩

def bounds (xs : List UInt32) := xs.foldl step ⟨4294967295, 0⟩

def report (xs : List UInt32) : Report :=
  if xs.length = 0 then .empty else .limits (bounds xs).low (bounds xs).high

def range? (xs : List UInt32) : Option UInt32 :=
  match report xs with
  | .empty => none
  | .limits lo hi => some (hi - lo)

def scanSpec (xs : List UInt32) (p : Policy) : Contract scan p where
  pre := fun ρ h _ => (ρ .here).Models h xs
  post := fun _ h hist r after events => after = h ∧ events = hist ∧ r = Representation.pack (report xs)
  correct := by
    intro ρ h hist rep
    unfold scan Bounds.mk.sysBuild Bounds.low.sysField Bounds.high.sysField
      Report.empty.sysBuild Report.limits.sysBuild Expr.inl Expr.inr
    sys_wp
    sys_slice rep
    sys_loop (fun i acc heap trace =>
      heap = h ∧ trace = hist ∧ acc = Representation.pack (bounds (xs.take i)))
    · exact ⟨rfl, rfl, rfl⟩
    · rintro i hi _ _ _ ⟨rfl, rfl, rfl⟩
      have index : (UInt32.ofNat i).toNat = i := UInt32.toNat_ofNat_of_lt
        (Nat.lt_trans hi (ρ .here).size.toNat_lt)
      rw [rep.1] at hi
      sys_wp
      refine ⟨_, _, rep.load _ (by rwa [index]), ?_⟩
      rw [List.take_succ_eq_append_getElem hi]
      simp only [index, bounds, List.foldl_append, List.foldl_cons, List.foldl_nil, step]
      let b := bounds (xs.take i)
      constructor <;> intro l <;> constructor <;> intro r
      all_goals
        first | change xs[i] < b.low at l | change b.low ≤ xs[i] at l
        first | change b.high < xs[i] at r | change xs[i] ≤ b.high at r
        rw [show (xs.take i).foldl step ⟨4294967295, 0⟩ = b from rfl]
        first | rw [ite_eq_left l] | rw [ite_eq_right (UInt32.not_lt.mpr l)]
        first | rw [ite_eq_left r] | rw [ite_eq_right (UInt32.not_lt.mpr r)]
        exact ⟨trivial, rfl⟩
    · rintro acc _ _ ⟨rfl, rfl, rfl⟩
      rw [rep.1, List.take_length]
      constructor
      · intro zero
        rw [report, ite_eq_left (by rw [← rep.1, zero]; rfl)]
        exact ⟨rfl, rfl, rfl⟩
      · intro nz
        rw [report, ite_eq_right (by rw [← rep.1]; exact fun e => nz (UInt32.toNat_inj.mp e))]
        exact ⟨rfl, rfl, rfl⟩

def widthSpec (xs : List UInt32) (p : Policy) : Contract width p where
  pre := fun ρ h _ => (ρ .here).Models h xs
  post := fun _ h hist result after events =>
    after = h ∧ events = hist ∧ result = Representation.pack (range? xs)
  correct := by
    intro ρ h hist rep
    unfold width Report.sysMatch Arm.binders Expr.noneE Expr.someE
    sys_wp
    apply (scanSpec xs p).use
    · exact rep
    rintro r _ _ ⟨rfl, rfl, rfl⟩
    unfold range?
    cases report xs
    · exact .inl ⟨rfl, rfl, rfl, rfl⟩
    · exact .inr ⟨rfl, rfl, rfl, rfl⟩

def exampleSpec : Contract exampleProgram Policy.reliable where
  pre := fun ρ h _ => ∃ xs, (ρ .here).Models h xs
  post := fun ρ h hist result after events =>
    after = h ∧ events = hist ∧ ∀ xs, (ρ .here).Models h xs →
      result = (range? xs).getD (ρ (.there .here))
  correct := by
    rintro ρ h hist ⟨xs, rep⟩
    unfold exampleProgram Program.matchOption
    sys_wp
    apply (widthSpec xs _).use
    · exact rep
    rintro r _ _ ⟨rfl, rfl, rfl⟩
    cases e : range? xs
    · refine .inl ⟨rfl, rfl, rfl, ?_⟩
      intro ys other
      rw [← rep.unique other, e]
      rfl
    · refine .inr ⟨rfl, rfl, rfl, ?_⟩
      intro ys other
      rw [← rep.unique other, e]
      rfl

end
end MLIR.Sys.Span
