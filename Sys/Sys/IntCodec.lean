module
public import Sys.Program

/-! Store a narrow scalar in one word, using its ordinary widening cast.
Two-word scalars use the low word first on every target. -/
namespace Sys
@[expose] public section

private theorem joinWords (x : BitVec 64) :
    ((x.setWidth 32).setWidth 64 |||
      (((x >>> 32).setWidth 32).setWidth 64 <<< 32)) = x := by
  ext i hi
  by_cases h : i < 32
  · simp [h, BitVec.getElem_shiftLeft, BitVec.getLsbD_eq_getElem hi]
  · have h' : 32 ≤ i := by omega
    simp [h, h', BitVec.getElem_shiftLeft, BitVec.getLsbD_eq_getElem hi, show i - 32 < 32 by omega]

/-- Relate the scalar to the word or pair used by the existing storage proofs. -/
structure IntCodec (k : IntKind) where
  shape : Ty
  encode : BitVec k.bits → Value shape
  split : {Γ : List Ty} → Expr Γ (.int k) → Expr Γ shape
  join : {Γ : List Ty} → Expr Γ shape → Expr Γ (.int k)
  split_eval : ∀ {Γ} (ρ : Env Γ) x, (split x).eval ρ = encode (x.eval ρ)
  join_eval : ∀ {Γ} (ρ : Env Γ) x v, x.eval ρ = encode v → (join x).eval ρ = v

def IntCodec.small (k : IntKind) (fits : k.bits ≤ 32) : IntCodec k where
  shape := .u32
  encode x := UInt32.ofBitVec (k.resize 32 x)
  split := .toWord
  join := .fromWord k
  split_eval := by intros; rfl
  join_eval := by
    intro Γ ρ x v hx
    simp only [Expr.eval, hx, UInt32.toBitVec_ofBitVec, IntKind.resize]
    ext i hi
    rw [BitVec.getElem_setWidth, BitVec.getLsbD_eq_getElem (show i < 32 by omega)]
    split <;> simp [BitVec.getElem_signExtend, hi]

def IntCodec.large (k : IntKind) (size : k.bits = 64) : IntCodec k where
  shape := .prod .u32 .u32
  encode x :=
    let u := k.resize 64 x
    (UInt32.ofBitVec (u.setWidth 32), UInt32.ofBitVec ((u >>> 32).setWidth 32))
  split x :=
    let u := Expr.intCast .u64 x
    .pair (.toWord u) (.toWord (.intShift false u (.integer .u64 32)))
  join x := .intCast k (.intOp .bor (.fromWord .u64 (.fst x))
    (.intShift true (.fromWord .u64 (.snd x)) (.integer .u64 32)))
  split_eval := by intros; rfl
  join_eval := by
    intro Γ ρ x v hx
    simp only [Expr.eval, hx]
    change (((k.resize 64 v).setWidth 32).setWidth 64 |||
      ((((k.resize 64 v) >>> 32).setWidth 32).setWidth 64 <<< 32)).setWidth k.bits = v
    rw [joinWords, ← size, BitVec.setWidth_eq]
    simp [IntKind.resize]

def IntKind.codec (k : IntKind) : IntCodec k :=
  if h : k.bits ≤ 32 then .small k h else .large k (by cases k <;> simp [bits] at *)

end
end Sys
