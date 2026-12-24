module
public import Sys.File

/-! A two-byte record crosses arbitrary read boundaries. A dangling low
byte is detected at EOF, independently of the transformation applied. -/
open MetaCompilation.Runtime
namespace Sys.Binary
@[expose] public section

abbrev Pair := UInt8 × UInt8

def pairs (convert : PureFn Pair UInt8) : Stream.Step (Option UInt8) where
  program :=
    let applyPair := convert.program
    sys% (input : Option UInt8 × UInt32) do
      match fst input with
      | none => return (some (intCast UInt8 (snd input)), none UInt32)
      | some lo =>
        let y ← call applyPair (lo, intCast UInt8 (snd input))
        return (none UInt8, some (intCast UInt32 y))
  model := fun (prev, word) =>
    match prev with
    | none => (some word.toUInt8, none)
    | some lo => (none, some (convert.model (lo, word.toUInt8)).toUInt32)
  correct := by
    rintro ⟨prev, x⟩ ρ h hist p input
    sys_option prev using input
    rename_i lo
    sys_pure_call convert using (lo, x.toUInt8)

def complete : PureFn (Option UInt8) Bool where
  program := sys% (prev : Option UInt8) do
    match prev with
    | none => return true
    | some byte => return false
  model := Option.isNone
  correct := by
    rintro prev ρ h hist p input
    sys_option prev using input

def bytes (xs : List Pair) : File.Bytes :=
  xs.flatMap fun p => [p.1, p.2]

theorem transform_pairs (f : PureFn Pair UInt8) (xs : List Pair) :
    File.transform (pairs f) none (bytes xs) = (none, xs.map f.model) := by
  induction xs with
  | nil => rfl
  | cons pair rest ih =>
    change File.transform (pairs f) none ([pair.1, pair.2] ++ bytes rest) = _
    rw [File.transform_append]
    have first : File.transform (pairs f) none [pair.1, pair.2] = (none, [f.model pair]) := by
      simp [File.transform, pairs, Stream.run, Stream.advance]
    rw [first]
    simp [ih]

theorem transform_truncated (f : PureFn Pair UInt8) (xs : List Pair) (last : UInt8) :
    File.transform (pairs f) none (bytes xs ++ [last]) = (some last, xs.map f.model) := by
  rw [File.transform_append, transform_pairs]
  simp [File.transform, pairs, Stream.run, Stream.advance]

theorem partition (input : File.Bytes) :
    ∃ xs, input = bytes xs ∨ ∃ last, input = bytes xs ++ [last] := by
  match input with
  | [] => exact ⟨[], .inl rfl⟩
  | [b] => exact ⟨[], .inr ⟨b, rfl⟩⟩
  | a :: b :: rest =>
    obtain ⟨xs, h⟩ := partition rest
    refine ⟨(a, b) :: xs, ?_⟩
    rcases h with rfl | ⟨last, rfl⟩
    · exact .inl rfl
    · exact .inr ⟨last, rfl⟩

theorem valid_iff (f : PureFn Pair UInt8) (input : File.Bytes) :
    complete.model (File.transform (pairs f) none input).1 = true ↔
      ∃ xs, input = bytes xs := by
  constructor
  · intro ok
    obtain ⟨xs, h | ⟨last, h⟩⟩ := partition input
    · exact ⟨xs, h⟩
    · rw [h, transform_truncated] at ok
      contradiction
  · rintro ⟨xs, rfl⟩
    rw [transform_pairs]
    rfl

/-- One output byte per complete record and at most one pending byte.
A previous read may already have delivered the first byte of a record. -/
theorem balance_from (f : PureFn Pair UInt8) (initial : Option UInt8) (input : File.Bytes) :
    let result := File.transform (pairs f) initial input
    2 * result.2.length + (if result.1.isSome then 1 else 0) =
      input.length + (if initial.isSome then 1 else 0) := by
  let P := fun (xs : File.Bytes) (prev : Option UInt8) (out : File.Bytes) =>
    2 * out.length + (if prev.isSome then 1 else 0) = xs.length + (if initial.isSome then 1 else 0)
  refine File.invariant (pairs f) initial P rfl ?_ input
  intro xs prev out byte ih
  cases prev <;> simp [P, File.transform, Stream.run, Stream.advance, pairs] at ih ⊢ <;> omega

theorem balance (f : PureFn Pair UInt8) (input : File.Bytes) :
    let result := File.transform (pairs f) none input
    2 * result.2.length + (if result.1.isSome then 1 else 0) = input.length :=
  balance_from f none input

theorem chunk_bound (f : PureFn Pair UInt8) (initial : Option UInt8)
    (chunk : File.Bytes) (small : chunk.length ≤ File.capacity) :
    (File.transform (pairs f) initial chunk).2.length ≤ 2048 := by
  have count := balance_from f initial chunk
  dsimp only at count
  unfold File.capacity at small
  split at count <;> split at count <;> omega

def littleEndian : PureFn Pair UInt16 where
  program := sys% (p : UInt8 × UInt8) do
    let lo := intCast UInt16 (fst p)
    let hi := intCast UInt16 (snd p)
    return lo + hi * (256 : UInt16)
  model := fun p => p.1.toUInt16 + p.2.toUInt16 * 256
  correct := by
    rintro ⟨lo, hi⟩ ρ h hist p input
    apply Program.wp_sound
    simp only [Program.wp, Expr.eval, Env.push, input]
    exact ⟨rfl, trivial, trivial⟩

theorem littleEndian_exact (lo hi : UInt8) :
    (littleEndian.model (lo, hi)).toNat = lo.toNat + hi.toNat * 256 := by
  simp [littleEndian, UInt16.toNat_add, UInt16.toNat_mul]
  have := hi.toNat_lt
  have := lo.toNat_lt
  omega

end
end Sys.Binary
