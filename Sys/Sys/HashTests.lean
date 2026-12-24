module
import Sys.Eval
meta import Sys.Eval
import Sys.HashExample
meta import Sys.HashExample

open MetaCompilation.Runtime

namespace Sys.Hash.Tests
open Sys.Storage

example (s : Slice) : ¬Ready s 0 := fun zero => Nat.lt_irrefl 0 zero.positive

example : ¬Ready ⟨⟨0⟩, 9⟩ 2 := fun small => absurd small.space (by decide)
example (s : Slice) : ¬Ready s 4294967295 := by
  intro huge
  have space : 5 * 4294967295 ≤ s.size.toNat := huge.space
  have := s.size.toNat_lt
  omega

example : ¬(Bucket.two 7 1 7 2).Good := fun dup => dup rfl

example : ¬Located 2 1 (.one 0 123) := by
  intro bad
  exact absurd (bad 0 (by decide)) (by decide)

def table : Handle := (⟨⟨0⟩, 5⟩, (1 : UInt32))

-- A corrupt occupancy word has no model, even with all payloads initialized.
example (own : Bool) (m : Map) :
    ¬Models table #[some ⟨5, own, fun _ => some (3#32)⟩] own m := by
  rintro ⟨rows, rep, _⟩
  obtain ⟨f, raw, contents⟩ := rep.data
  have cells : f = fun _ => some (3#32) := (raw.unique
    (show Raw table.1 _ own (fun _ => some (3#32)) from rfl)).2
  have bad := (contents 0 (by decide)).used
  rw [cells] at bad
  cases row : rows 0 <;> simp [row, Bucket.image] at bad

example : (Bucket.two 0 1 2 3).put 4 5 = none := rfl
example : (Bucket.two 0 1 2 3).put 2 0 = some (.two 0 1 2 0) := rfl
example : ((Bucket.two 0 1 2 3).erase 0).put 4 5 = some (.two 2 3 4 5) := rfl

def exercise := sys% (s : Slice, n : UInt32, a : UInt32, b : UInt32, c : UInt32) do
  let t ← call initTable s n
  call put t a b
  call put t b a
  let ok ← call put t c a
  let found ← call get? t b
  return (ok, found)

private def test : Bool :=
  let ρ : Env [.slice, .u32, .u32, .u32, .u32] := Env.push (Env.push (Env.push (Env.push (Env.push Env.empty
    (t := .u32) 2) (t := .u32) 1) (t := .u32) 0) (t := .u32) 1) (t := .slice) table.1
  match (exercise.eval Policy.reliable.fallback ρ #[some ⟨5, false, fun _ => none⟩] []).2 with
  | .error _ => false
  | .ok ((ok, tag, x), _) => !ok && tag == (1 : UInt32) && x == (0 : UInt32)

#guard test
end Sys.Hash.Tests
