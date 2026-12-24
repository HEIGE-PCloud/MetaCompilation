module

import Sys.Stream
import Sys.Eval
meta import Sys.Stream
meta import Sys.Eval

open MetaCompilation.Runtime

namespace Sys.StreamTests

-- Skip the initial word, then emit alternate words. The saved flag
-- decides the first action after an odd-length read.
def alternate : Stream.Step Bool where
  program := sys% (input : Bool × UInt32) do
    if fst input then return (false, some (snd input))
    return (true, none UInt32)
  model := fun (keep, x) => (!keep, if keep then some x else none)
  correct := by
    rintro ⟨keep, x⟩ ρ h hist p arg
    sys_wp
    simp only [Expr.someE, Expr.eval, arg]
    cases keep
    · exact ⟨False.elim ∘ Bool.false_ne_true, fun _ => rfl⟩
    · exact ⟨fun _ => rfl, fun h => nomatch h⟩

#guard [[], [4], [8, 15], [], [16, 23, 42]].foldl (Stream.resume alternate) (false, []) ==
  (false, [8, 16, 42])
#guard Stream.run alternate true [4, 8, 15, 16, 23] == (false, [4, 15, 23])

private def process (initial : Bool) (xs : List UInt32) := do
  let n := xs.length.toUInt32
  let ρ : Env [.slice, .bool] :=
    Env.push (t := .slice) (Env.push (t := .bool) Env.empty initial) ⟨⟨0⟩, n⟩
  let heap : Heap := #[some ⟨n, false, fun i => xs[i]?.map UInt32.toBitVec⟩]
  let ((next, used), after) ← ((Stream.chunk alternate).eval Policy.unrestricted.fallback ρ heap []).2
  let words ← (List.range used.toNat).mapM fun i => do
    let (v, _) ← Heap.load n ⟨0⟩ (BitVec.ofNat 64 i) after
    return UInt32.ofBitVec v
  return (next, words)

#guard process true [] matches .ok (true, [])
#guard process false [7] matches .ok (true, [])
#guard process true [7] matches .ok (false, [7])
#guard process false [4, 8, 15, 16, 23, 42] matches .ok (false, [8, 16, 42])
#guard process true [4, 8, 15, 16, 23] matches .ok (false, [4, 15, 23])

end Sys.StreamTests
