module
public import MLIR.Source.Bytes
public import MLIR.SSA.ByteOps
public import MLIR.SSA.Func
public import MLIR.SSA.Syntax

open MetaCompilation.Runtime

namespace MLIR.Source.Bytes
open SSA
@[expose] public section

def Program.intrinsic : Program → LLVM.Intrinsic
  | .memcpy => .memcpy
  | .memmove => .memmove

abbrev Args (t : Target) := [SSA.Ty.ptr, LLVM.sizeTy t, .ptr, LLVM.sizeTy t, LLVM.sizeTy t]

def Program.lower (p : Program) (t : Target) : Func t (Args t) [] ByteHeap := .single <|
  ssa% (d : SSA.Ty.ptr, di : LLVM.sizeTy t, s : SSA.Ty.ptr, si : LLVM.sizeTy t, n : LLVM.sizeTy t) {
    let (dst) := (LLVM.gep t) (d, di);
    let (src) := (LLVM.gep t) (s, si);
    let () := (LLVM.transfer t p.intrinsic) (dst, src, n);
    return ()
  }

/-- Two base pointers, two byte offsets and one common length. -/
def args (t : Target) (d s : Region) : Vals t (Args t) :=
  ᵖ[⟨d.base, 0⟩, BitVec.ofNat t.bits d.offset, ⟨s.base, 0⟩,
    BitVec.ofNat t.bits s.offset, BitVec.ofNat t.bits d.bytes]

def Fits (t : Target) (d s : Region) := d.limit < t.limit ∧ s.limit < t.limit

theorem exactSize {t : Target} {n : Nat} (h : n < t.limit) :
    (BitVec.ofNat t.bits n).toNat = n := by
  have pow : t.limit ≤ 2 ^ t.bits := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h pow)]

theorem gep_ok {d : Region} (fits : d.limit < t.limit) (m : ByteHeap) (run) :
    (LLVM.gep t).eval ᵖ[⟨d.base, 0⟩, BitVec.ofNat t.bits d.offset] run m =
      .ok (ᵖ[⟨d.base, d.offset⟩], m) := by
  have bound : d.offset < t.limit := by unfold Region.limit at fits; omega
  simp only [LLVM.gep, SSA.Op.simple, LLVM.pointerAdd, exactSize bound, Nat.zero_add, bound,
    ↓reduceIte, bind, Except.bind, pure, Except.pure]

theorem transfer_eval (op : LLVM.Intrinsic) {d s : Region} (fits : Fits t d s)
    (len : d.bytes = s.bytes) (m : ByteHeap) (run) :
    (LLVM.transfer t op).eval ᵖ[⟨d.base, d.offset⟩, ⟨s.base, s.offset⟩,
      BitVec.ofNat t.bits d.bytes] run m =
    (do let m' ← op.eval m d s; pure ((.nil : Vals t []), m')) := by
  obtain ⟨hd, hs⟩ := fits
  have size : d.bytes < t.limit := by unfold Region.limit at hd; omega
  have same : (⟨s.base, s.offset, d.bytes⟩ : Region) = s := by rw [len]
  simp only [LLVM.transfer, SSA.Op.simple, exactSize size, same, Nat.not_le.mpr hd,
    Nat.not_le.mpr hs, or_self, ↓reduceIte]

/-- Even on a faulty input, address lowering must not silently truncate
an offset or change the modeled intrinsic's outcome. -/
theorem Program.lower_eval (p : Program) {d s : Region} (fits : Fits t d s)
    (len : d.bytes = s.bytes) (m : ByteHeap) :
    (p.lower t).eval (args t d s) m =
      (do let m' ← p.intrinsic.eval m d s; pure ((.nil : Vals t []), m')) := by
  simp only [lower, Func.single, Func.eval, args, SSA.Block.namedLet, SSA.Block.letE,
    SSA.Block.eval, Pack.select, Pack.get, Pack.append, gep_ok fits.1, gep_ok fits.2,
    transfer_eval _ fits len, bind, Except.bind]
  cases p.intrinsic.eval m d s <;> rfl

theorem move_iff (m : ByteHeap) (d s : Region) :
    (∃ m', m.memmove d s = .ok m') ↔ CanMove m d s := by
  simp only [ByteHeap.memmove_iff, ByteHeap.resolve_iff, CanMove, Live]

theorem Program.wp_iff (p : Program) (m : ByteHeap) (d s : Region) :
    p.wp m d s ↔ ∃ m', p.intrinsic.eval m d s = .ok m' := by
  cases p with
  | memmove => exact (move_iff m d s).symm
  | memcpy =>
    simp only [wp, CanCopy, ← move_iff, intrinsic, LLVM.Intrinsic.eval, ByteHeap.memcpy_move]
    exact ⟨fun ⟨⟨m', ok⟩, sep⟩ => ⟨m', sep, ok⟩, fun ⟨m', sep, ok⟩ => ⟨⟨m', ok⟩, sep⟩⟩

/-- On representable ranges with a common length, the source condition
is also necessary for success in the generated SSA model. -/
theorem Program.lower_success_iff (p : Program) {d s : Region} (fits : Fits t d s)
    (len : d.bytes = s.bytes) (m : ByteHeap) :
    (∃ m', (p.lower t).eval (args t d s) m = .ok (.nil, m')) ↔ p.wp m d s := by
  rw [p.wp_iff]
  simp only [p.lower_eval fits len]
  cases p.intrinsic.eval m d s <;> simp [bind, Except.bind, pure, Except.pure]

theorem move_effect {m m' : ByteHeap} {d s : Region}
    (ok : m.memmove d s = .ok m') : Effect m d s m' := by
  refine ⟨fun _ hi => ByteHeap.memmove_read ok hi, fun _ _ => ByteHeap.memmove_outside ok,
    ?_, ?_, ?_⟩
  · obtain ⟨_, _, _, _, _, rfl⟩ := ByteHeap.move_result ok
    simp
  · obtain ⟨_, _, _, _, _, rfl⟩ := ByteHeap.move_result ok
    intro k ne
    simp [Ne.symm ne]
  · obtain ⟨a, b, live, _, _, rfl⟩ := ByteHeap.move_result ok
    have found := (ByteHeap.resolve_iff.mp live).1
    have inside : d.base.id < m.size := by
      by_cases h : d.base.id < m.size
      · exact h
      · simp [h] at found
    exact ⟨a, a.write d.offset d.bytes (fun j => b.data (s.offset + j)), found,
      by simp [inside], rfl, rfl⟩

theorem Program.lower_correct (p : Program) {m : ByteHeap} {d s : Region}
    (fits : Fits t d s) (pre : p.wp m d s) :
    ∃ m', (p.lower t).eval (args t d s) m = .ok (.nil, m') ∧ p.Executes m d s m' := by
  obtain ⟨m', ok⟩ := (p.wp_iff m d s).mp pre
  have move : m.memmove d s = .ok m' := by
    cases p with
    | memcpy => exact (ByteHeap.memcpy_move.mp ok).2
    | memmove => exact ok
  refine ⟨m', ?_, pre, move_effect move⟩
  rw [p.lower_eval fits ((move_iff m d s).mp ⟨m', move⟩).2.2, ok]
  rfl

def inputs (t : Target) (P : Pre) : SSA.Pre t (Args t) ByteHeap := fun ρ m =>
  ∃ d s, P m d s ∧ Fits t d s ∧ ρ = args t d s

structure Compiled (t : Target) (src : Certified P) where
  target : SSA.Verified (inputs t P) []
  refines : ∀ m d s, P m d s → Fits t d s →
    ∃ m', target.code.eval (args t d s) m = .ok (.nil, m') ∧ src.program.Executes m d s m'

def compile (t : Target) (src : Certified P) : Compiled t src where
  target := {
    code := src.program.lower t
    safe := by
      rintro _ m ⟨d, s, pre, fits, rfl⟩
      obtain ⟨m', run, _⟩ := src.program.lower_correct fits (src.safe m d s pre)
      exact ⟨.nil, m', run⟩
  }
  refines := fun m d s pre fits => src.program.lower_correct fits (src.safe m d s pre)

end
end MLIR.Source.Bytes
