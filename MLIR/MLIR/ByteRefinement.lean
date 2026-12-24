module

public import MetaCompilation.Runtime.ByteMemory
public import MLIR.Safety

open MetaCompilation.Runtime

namespace MLIR
@[expose] public section

namespace ByteHeap
open MetaCompilation.Runtime.ByteHeap
variable (order : Endian)

theorem op_encode (op : Op Γ t) (ρ : Inputs Γ) (h : Heap) :
    op.evalWith (model order) ρ (h.encode order) = liftResult order (op.eval ρ h) := by
  cases op with
  | alloc n => exact alloc_encode order h n
  | load a i => exact load_encode order h _ (ρ a) (ρ i)
  | divu x y =>
    simp only [Op.eval, Op.evalWith]
    split <;> rfl
  | _ => rfl

/-- Executing on encoded bytes preserves the first fault, or the exact
return value and the encoding of the entire resulting heap. -/
theorem eval_encode (p : Block Γ) (ρ : Inputs Γ) (h : Heap) :
    p.evalWith (model order) ρ (h.encode order) = liftResult order (p.eval ρ h) := by
  induction p generalizing h with
  | ret => rfl
  | letE op body ih =>
    rw [Block.evalWith, op_encode]
    change _ = liftResult order (op.eval ρ h >>= fun (x, h') => body.eval (Env.push ρ x) h')
    cases op.eval ρ h with
    | error => rfl
    | ok v => exact ih (Env.push ρ v.1) v.2
  | @store Γ n x a i body ih =>
    rw [Block.evalWith, store_encode]
    change _ = liftResult order (Heap.store n (ρ a) (ρ i) (ρ x) h >>= fun (_, h') => body.eval ρ h')
    cases Heap.store n (ρ a) (ρ i) (ρ x) h with
    | error => rfl
    | ok v => exact ih ρ v.2
  | @dealloc Γ n a body ih =>
    rw [Block.evalWith, dealloc_encode]
    change _ = liftResult order (Heap.dealloc n (ρ a) h >>= fun (_, h') => body.eval ρ h')
    cases Heap.dealloc n (ρ a) h with
    | error => rfl
    | ok v => exact ih ρ v.2
  | branch c yes no iy ino =>
    by_cases hc : ρ c = true
    · simp only [Block.eval, Block.evalWith, hc]; exact iy ρ h
    · simp only [Block.eval, Block.evalWith, hc]; exact ino ρ h

end ByteHeap

/-- Existing certificates apply to both byte orders on encoded input heaps. -/
theorem Verified.eval_bytes {P : Pre Γ} (p : Verified P) (order : Endian) (ρ : Inputs Γ)
    (h : Heap) (pre : P ρ h) :
    ∃ x h', p.code.evalWith (ByteHeap.model order) ρ (h.encode order) =
      .ok (x, Heap.encode h' order) := by
  obtain ⟨x, h', he⟩ := (safe_iff _ _).mp p.safe ρ h pre
  exact ⟨x, h', by rw [ByteHeap.eval_encode, he]; rfl⟩

end
end MLIR
