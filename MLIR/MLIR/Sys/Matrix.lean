module
public import MLIR.Sys.MatrixModel
public import MLIR.Sys.Automation
public import MLIR.Sys.Syntax
public import MLIR.Sys.Compile

namespace MLIR.Sys.Matrix
open Storage
@[expose] public section

def fetch (layout : Layout) :=
  match layout with
  | .rows => sys% (b : Slice, k : UInt32, n : UInt32, t : UInt32, j : UInt32) do
      get b (t * n + j)
  | .columns => sys% (b : Slice, k : UInt32, n : UInt32, t : UInt32, j : UInt32) do
      get b (j * k + t)

def fetchSpec (layout : Layout) (B : Data) (p : Policy) : Contract (fetch layout) p where
  pre := fun ρ h _ =>
    let k := ρ (.there .here)
    let n := ρ (.there (.there .here))
    Input (ρ .here) h layout k.toNat n.toNat B ∧
      ρ (.there (.there (.there .here))) < k ∧ ρ (.there (.there (.there (.there .here)))) < n
  post := fun ρ h hist x after events =>
    x = B (ρ (.there (.there (.there .here)))).toNat
      (ρ (.there (.there (.there (.there .here))))).toNat ∧ after = h ∧ events = hist
  correct := by
    rintro ρ h hist ⟨rep, ht, hj⟩
    cases layout <;> simp only [fetch] <;> sys_wp
    · exact ⟨_, rep.row ht hj, rfl⟩
    · exact ⟨_, rep.column ht hj, rfl⟩

def inner (layout : Layout) :=
  let readB := fetch layout
  sys% (a : Slice, b : Slice, k : UInt32, n : UInt32, i : UInt32, j : UInt32) do
    fold k 0 fun t acc => do
      let x ← get a (i * k + t)
      let y ← call readB b k n t j
      return acc + x * y

def innerSpec (layout : Layout) (A B : Data) (m : Nat) (p : Policy) :
    Contract (inner layout) p where
  pre := fun ρ h _ =>
    let k := ρ (.there (.there .here))
    let n := ρ (.there (.there (.there .here)))
    Input (ρ .here) h .rows m k.toNat A ∧
      Input (ρ (.there .here)) h layout k.toNat n.toNat B ∧
      (ρ (.there (.there (.there (.there .here))))).toNat < m ∧
      ρ (.there (.there (.there (.there (.there .here))))) < n
  post := fun ρ h hist x after events =>
    let i := ρ (.there (.there (.there (.there .here))))
    let j := ρ (.there (.there (.there (.there (.there .here)))))
    x = dot A B i.toNat j.toNat (ρ (.there (.there .here))).toNat ∧ after = h ∧ events = hist
  correct := by
    rintro ρ h hist ⟨left, right, hi, hj⟩
    let i := ρ (.there (.there (.there (.there .here))))
    let j := ρ (.there (.there (.there (.there (.there .here)))))
    let k := ρ (.there (.there .here))
    unfold inner
    sys_wp
    sys_loop (fun t acc heap events =>
      acc = dot A B i.toNat j.toNat t ∧ heap = h ∧ events = hist)
    · exact ⟨rfl, rfl, rfl⟩
    · rintro t ht _ _ _ ⟨rfl, rfl, rfl⟩
      have exactT : (UInt32.ofNat t).toNat = t := UInt32.toNat_ofNat_of_lt (Nat.lt_trans ht k.toNat_lt)
      have lt : UInt32.ofNat t < k := UInt32.lt_iff_toNat_lt.mpr (exactT.symm ▸ ht)
      sys_wp
      refine ⟨_, _, left.row (i := i) (j := UInt32.ofNat t) hi lt, ?_⟩
      apply (fetchSpec layout B p).use
      · exact ⟨right, lt, hj⟩
      rintro _ _ _ ⟨rfl, rfl, rfl⟩
      refine ⟨?_, rfl, rfl⟩
      change dot A B i.toNat j.toNat t +
        A i.toNat (UInt32.ofNat t).toNat * B (UInt32.ofNat t).toNat j.toNat = _
      rw [exactT, dot]
    · exact fun _ _ _ result => result

/-- Kernel choice is static. Each implementation must meet the same
dot-product contract at every valid call site. -/
structure Kernel (layout : Layout) where
  program : Program [.slice, .slice, .u32, .u32, .u32, .u32] .u32
  correct : ∀ A B m p ρ h hist, (innerSpec layout A B m p).pre ρ h hist →
    (program.denote ρ).Triple p h hist ((innerSpec layout A B m p).post ρ h hist)

def scalar (layout : Layout) : Kernel layout :=
  ⟨inner layout, fun A B m p => (innerSpec layout A B m p).correct⟩

namespace Kernel

def contract (kernel : Kernel layout) (A B : Data) (m : Nat) (p : Policy) :
    Contract kernel.program p :=
  ⟨(innerSpec layout A B m p).pre, (innerSpec layout A B m p).post, kernel.correct A B m p⟩

def multiply (kernel : Kernel layout) :=
  let entry := kernel.program
  sys% (a : Slice, b : Slice, c : Slice, m : UInt32, k : UInt32, n : UInt32) do
    for i in [:m] do
      for j in [:n] do
        let x ← call entry a b k n i j
        set c (i * n + j) x

end Kernel

structure Ready (a b c : Slice) (m k n : UInt32) (h : Heap)
    (layout : Layout) (A B : Data) (own : Bool) : Prop where
  left : Input a h .rows m.toNat k.toNat A
  right : Input b h layout k.toNat n.toNat B
  extent : c.size.toNat = m.toNat * n.toNat
  output : ∃ f, Raw c h own f
  separateA : c.base.id ≠ a.base.id
  separateB : c.base.id ≠ b.base.id

def result (c : Slice) (m k n : UInt32) (h after : Heap)
    (A B : Data) (own : Bool) (hist events : History) :=
  events = hist ∧ Input c after .rows m.toNat n.toNat (product A B k.toNat) ∧
    Storage.Frame c h after ∧ ∃ f, Raw c after own f

namespace Kernel

def spec (kernel : Kernel layout) (A B : Data) (own : Bool) (p : Policy) :
    Contract kernel.multiply p where
  pre := fun ρ h _ =>
    Ready (ρ .here) (ρ (.there .here)) (ρ (.there (.there .here)))
      (ρ (.there (.there (.there .here)))) (ρ (.there (.there (.there (.there .here)))))
      (ρ (.there (.there (.there (.there (.there .here)))))) h layout A B own
  post := fun ρ h hist _ after events =>
    result (ρ (.there (.there .here))) (ρ (.there (.there (.there .here))))
      (ρ (.there (.there (.there (.there .here)))))
      (ρ (.there (.there (.there (.there (.there .here)))))) h after A B own hist events
  correct := by
    intro ρ h hist ready
    let c := ρ (.there (.there .here))
    let m := ρ (.there (.there (.there .here)))
    let k := ρ (.there (.there (.there (.there .here))))
    let n := ρ (.there (.there (.there (.there (.there .here)))))
    let C := product A B k.toNat
    let done := fun count heap ev =>
      Written c h heap own m.toNat n.toNat C count ∧ ev = hist
    unfold multiply
    sys_wp
    sys_loop (fun i _ => done (i * n.toNat))
    · obtain ⟨f, raw⟩ := ready.output
      rw [Nat.zero_mul]
      exact ⟨Written.initial ready.extent raw, rfl⟩
    · rintro i hi _ heap _ ⟨w, rfl⟩
      have row : (UInt32.ofNat i).toNat = i := UInt32.toNat_ofNat_of_lt (Nat.lt_trans hi m.toNat_lt)
      sys_wp
      sys_loop (fun j _ => done (i * n.toNat + j))
      · exact ⟨w, rfl⟩
      · rintro j hj _ cur _ ⟨w', rfl⟩
        have col : (UInt32.ofNat j).toNat = j := UInt32.toNat_ofNat_of_lt (Nat.lt_trans hj n.toNat_lt)
        have ri : (UInt32.ofNat i).toNat < m.toNat := by rwa [row]
        have cj : (UInt32.ofNat j).toNat < n.toNat := by rwa [col]
        sys_wp
        apply (kernel.contract A B m.toNat p).use
        · exact ⟨ready.left.stable w'.frame ready.separateA,
            ready.right.stable w'.frame ready.separateB, ri, cj⟩
        rintro _ _ _ ⟨rfl, rfl, rfl⟩
        rw [← row, ← col] at w'
        obtain ⟨after, stored, next⟩ := w'.store ri cj
        rw [row, col] at next
        exact ⟨after, stored, next, rfl⟩
      · intro _ after ev ok
        rw [Nat.succ_mul]
        exact ok
    · rintro _ after _ ⟨w, rfl⟩
      exact ⟨rfl, w.finish⟩

private theorem valid_all {I : Type} (witness : I) (Q : I → Post α)
    {tr : Trace α n} (all : ∀ i, tr.Valid p (Q i) hist) :
    tr.Valid p (fun x h events => ∀ i, Q i x h events) hist := by
  induction tr generalizing hist with
  | cut => trivial
  | done => exact all
  | fault => exact all witness
  | tau _ ih => exact ih all
  | ask _ _ ih => exact fun r hr => ih r (fun i => all i r hr)

/-- One executable for all shapes and contents satisfying the memory contract. -/
def checked (kernel : Kernel layout) (p : Policy) : Contract kernel.multiply p where
  pre := fun ρ h hist => ∃ A B own, (spec kernel A B own p).pre ρ h hist
  post := fun ρ h hist x after events =>
    ∀ A B own, (spec kernel A B own p).pre ρ h hist →
      (spec kernel A B own p).post ρ h hist x after events
  correct := by
    rintro ρ h hist ⟨A, B, own, ready⟩ budget
    let Inputs := {x : Data × Data × Bool // (spec kernel x.1 x.2.1 x.2.2 p).pre ρ h hist}
    let post := fun x : Inputs => (spec kernel x.val.1 x.val.2.1 x.val.2.2 p).post ρ h hist
    have all := valid_all (⟨(A, B, own), ready⟩ : Inputs) post
      (fun x => (spec kernel _ _ _ p).correct ρ h hist x.property budget)
    exact all.mono (fun _ _ _ ok a b o valid => ok ⟨(a, b, o), valid⟩)

def compiled (kernel : Kernel layout) (t : SSA.Target) :=
  compile t (kernel.checked (allocator t)).certify

end Kernel

def multiply (layout : Layout) := (scalar layout).multiply
def compiled (layout : Layout) (t : SSA.Target) := (scalar layout).compiled t

end
end MLIR.Sys.Matrix
