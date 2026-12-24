module
public import Sys.Program

/-! A Lean data type selects a closed Sys shape. Packing and decoding
are specification functions. Only Sys syntax constructs runtime values. -/
open MetaCompilation.Runtime

namespace Sys
@[expose] public section

class Representation (α : Type) where
  shape : Ty
  pack : α → Value shape
  decode : Value shape → Option α
  roundtrip : ∀ x, decode (pack x) = some x
  canonical : ∀ v x, decode v = some x → pack x = v

abbrev reprTy (α : Type) [r : Representation α] := r.shape

namespace Representation

variable {α β : Type}

theorem injective (r : Representation α) {x y : α} (same : r.pack x = r.pack y) : x = y :=
  Option.some.inj ((r.roundtrip x).symm.trans ((congrArg r.decode same).trans (r.roundtrip y)))

theorem valid_iff (r : Representation α) (v : Value r.shape) (x : α) :
    r.decode v = some x ↔ r.pack x = v :=
  ⟨r.canonical v x, fun e => e ▸ r.roundtrip x⟩

abbrev direct (t : Ty) : Representation (Value t) :=
  ⟨t, id, some, fun _ => rfl, fun _ _ eq => (Option.some.inj eq).symm⟩

@[reducible] instance : Representation UInt32 := direct .u32
@[reducible] instance : Representation Bool := direct .bool
@[reducible] instance : Representation Unit := direct .unit
@[reducible] instance : Representation Cell := direct .cell
@[reducible] instance : Representation Slice := direct .slice
@[reducible] instance : Representation Window := direct (.window false)

/-- Transport a representation along an explicit data isomorphism.
Both directions and both inverse proofs stay outside the runtime AST. -/
abbrev iso (r : Representation β) (to : α → β) (fromRep : β → α)
    (left : ∀ x, fromRep (to x) = x) (right : ∀ y, to (fromRep y) = y) :
    Representation α where
  shape := r.shape
  pack x := r.pack (to x)
  decode v := (r.decode v).map fromRep
  roundtrip x := by simp [r.roundtrip, left]
  canonical v x ok := by
    obtain ⟨y, decoded, rfl⟩ := Option.map_eq_some_iff.mp ok
    rw [right, r.canonical _ _ decoded]

@[reducible] instance : Representation UInt8 :=
  iso (direct (.int .u8)) UInt8.toBitVec UInt8.ofBitVec
    UInt8.ofBitVec_toBitVec UInt8.toBitVec_ofBitVec

@[reducible] instance : Representation UInt16 :=
  iso (direct (.int .u16)) UInt16.toBitVec UInt16.ofBitVec
    UInt16.ofBitVec_toBitVec UInt16.toBitVec_ofBitVec

@[reducible] instance : Representation UInt64 :=
  iso (direct (.int .u64)) UInt64.toBitVec UInt64.ofBitVec
    UInt64.ofBitVec_toBitVec UInt64.toBitVec_ofBitVec

@[reducible] instance : Representation Int8 :=
  iso (direct (.int .i8)) Int8.toBitVec Int8.ofBitVec
    Int8.ofBitVec_toBitVec Int8.toBitVec_ofBitVec

@[reducible] instance : Representation Int16 :=
  iso (direct (.int .i16)) Int16.toBitVec Int16.ofBitVec
    Int16.ofBitVec_toBitVec Int16.toBitVec_ofBitVec

@[reducible] instance : Representation Int32 :=
  iso (direct (.int .i32)) Int32.toBitVec Int32.ofBitVec
    Int32.ofBitVec_toBitVec Int32.toBitVec_ofBitVec

@[reducible] instance : Representation Int64 :=
  iso (direct (.int .i64)) Int64.toBitVec Int64.ofBitVec
    Int64.ofBitVec_toBitVec Int64.toBitVec_ofBitVec

abbrev product (a : Representation α) (b : Representation β) : Representation (α × β) where
  shape := .prod a.shape b.shape
  pack x := (a.pack x.1, b.pack x.2)
  decode v := do return (← a.decode v.1, ← b.decode v.2)
  roundtrip x := by simp [a.roundtrip, b.roundtrip]
  canonical v x ok := by
    cases l : a.decode v.1 <;> cases r : b.decode v.2 <;> simp [l, r] at ok
    subst x
    exact Prod.ext (a.canonical _ _ l) (b.canonical _ _ r)

@[reducible] instance [a : Representation α] [b : Representation β] : Representation (α × β) := product a b

/-- The inactive payload of a sum has one canonical encoding. There is
intentionally no padding instance for a storage handle. -/
class Padding (t : Ty) where
  zero : Value t
  term : {Γ : List Ty} → Expr Γ t
  eval : ∀ {Γ} (ρ : Env Γ), term.eval ρ = zero
  isZero : Value t → Bool
  valid : ∀ x, isZero x = true ↔ x = zero

instance (k : IntKind) : Padding (no_index (Ty.int k)) :=
  ⟨0, .integer k 0, fun _ => rfl, (· == 0), by simp⟩

instance : Padding (no_index Ty.u32) := ⟨0, .const 0, fun _ => rfl, (· == 0), by simp⟩
instance : Padding (no_index Ty.unit) := ⟨(), .unit, fun _ => rfl, fun _ => true, by simp⟩
instance : Padding (no_index Ty.bool) := ⟨false, .bool false, fun _ => rfl, (!·), by simp⟩

instance [l : Padding a] [r : Padding b] : Padding (no_index (Ty.prod a b)) where
  zero := (l.zero, r.zero)
  term := .pair l.term r.term
  eval ρ := by simp [Expr.eval, l.eval, r.eval]
  isZero x := l.isZero x.1 && r.isZero x.2
  valid x := by cases x; simp [l.valid, r.valid]

abbrev choice (a : Representation α) (b : Representation β)
    [l : Padding a.shape] [r : Padding b.shape] : Representation (Sum α β) where
  shape := .prod .u32 (.prod a.shape b.shape)
  pack
    | .inl x => (0, a.pack x, r.zero)
    | .inr y => (1, l.zero, b.pack y)
  decode v :=
    if v.1 = 0 ∧ r.isZero v.2.2 then (a.decode v.2.1).map Sum.inl
    else if v.1 = 1 ∧ l.isZero v.2.1 then (b.decode v.2.2).map Sum.inr
    else none
  roundtrip x := by
    cases x <;> simp [l.valid, r.valid, a.roundtrip, b.roundtrip]
  canonical v x ok := by
    rcases v with ⟨tag, u, w⟩
    dsimp only at ok
    split at ok
    · rename_i c
      obtain ⟨rfl, zero⟩ := c
      obtain rfl := (r.valid _).mp zero
      obtain ⟨z, found, rfl⟩ := Option.map_eq_some_iff.mp ok
      simp [a.canonical _ _ found]
    · split at ok
      · rename_i c
        obtain ⟨rfl, zero⟩ := c
        obtain rfl := (l.valid _).mp zero
        obtain ⟨z, found, rfl⟩ := Option.map_eq_some_iff.mp ok
        simp [b.canonical _ _ found]
      · contradiction

@[reducible] instance [a : Representation α] [b : Representation β]
    [Padding a.shape] [Padding b.shape] : Representation (Sum α β) := choice a b

abbrev optional (r : Representation α) [pad : Padding r.shape] : Representation (Option α) where
  shape := .prod .u32 r.shape
  pack
    | none => (0, pad.zero)
    | some x => (1, r.pack x)
  decode v :=
    if v.1 = 0 ∧ pad.isZero v.2 then some none
    else if v.1 = 1 then (r.decode v.2).map some
    else none
  roundtrip x := by cases x <;> simp [pad.valid, r.roundtrip]
  canonical v x ok := by
    rcases v with ⟨tag, u⟩
    dsimp only at ok
    split at ok
    · rename_i c
      obtain ⟨rfl, zero⟩ := c
      obtain rfl := (pad.valid _).mp zero
      cases ok; rfl
    · split at ok
      · rename_i c
        subst tag
        obtain ⟨z, found, rfl⟩ := Option.map_eq_some_iff.mp ok
        simp [r.canonical _ _ found]
      · contradiction

@[reducible] instance [r : Representation α] [Padding r.shape] : Representation (Option α) := optional r

end Representation
end
end Sys
