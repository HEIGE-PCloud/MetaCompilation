module

public import Sys.Borrow
public import Sys.Automation
public import Sys.Syntax

/-! The loop uses a logical strided view of a slice. Its callee contract
mentions only the words of the view, so the complementary view can be
framed around a call even when both share the same allocation. -/
open MetaCompilation.Runtime

namespace Sys.Sep.View
@[expose] public section

def add := sys% (s : Slice, start : UInt32, stride : UInt32, count : UInt32, delta : UInt32) do
  fold count () fun i acc => do
    let j := start + i * stride
    let x ← get s j
    set s j (x + delta)

def args (v : View) (d : UInt32) : Env [.slice, .u32, .u32, .u32, .u32] :=
  Env.push (t := .slice) (Env.push (t := .u32) (Env.push (t := .u32)
    (Env.push (t := .u32) (Env.push (t := .u32) Env.empty d) v.count) v.stride) v.start) v.slice

def index (v : View) (i : Nat) := v.start + UInt32.ofNat i * v.stride

variable {v : View} {owned : Bool} {xs : Nat → UInt32} {h : Heap} {i : Nat}

theorem index_exact (ok : (v.cells owned xs).holds h) (hi : i < v.count.toNat) :
    (v.index i).toNat = v.pos i := by
  have live := ok.2 i hi
  have small : v.pos i < 2^32 := by
    simp only [observe, loc, Bind.bind, Option.bind] at live
    split at live
    · contradiction
    · rename_i b _
      dsimp only at live
      by_cases inside : v.pos i < b.size.toNat
      · exact Nat.lt_trans inside b.size.toNat_lt
      · simp [inside] at live
  have fit : i < UInt32.size := Nat.lt_trans hi v.count.toNat_lt
  have exactI : (UInt32.ofNat i).toNat = i := UInt32.toNat_ofNat_of_lt fit
  unfold pos at small
  rw [index, UInt32.toNat_add, UInt32.toNat_mul, exactI,
    Nat.mod_eq_of_lt (show i * v.stride.toNat < 2^32 by omega), Nat.mod_eq_of_lt small]
  rfl

theorem at_point (ok : (v.cells owned xs).holds h) (hi : i < v.count.toNat) :
    (point .exclusive v.slice (v.index i) owned (some (xs i).toBitVec)).holds h := by
  rw [point_iff, index_exact ok hi]
  exact ok.2 i hi

theorem write (ok : (v.cells owned xs).holds h) (hi : i < v.count.toNat) (value : UInt32) :
    ∃ h', v.slice.store (v.index i) value h = .ok ((), h') ∧
      (v.cells owned (fun j => if j = i then value else xs j)).holds h' ∧
      Preserves (.exclusive v.contains) h h' := by
  obtain ⟨h', step, new⟩ := store_point (at_point ok hi) value
  have unchanged := store_preserves step
  have addr : (⟨v.slice.base, (v.index i).toNat⟩ : Location) = v.loc i := by
    rw [index_exact ok hi]; rfl
  rw [addr] at unchanged
  refine ⟨h', step, ⟨ok.1, ?_⟩, ?_⟩
  · intro j hj
    by_cases eq : j = i
    · subst j
      rw [point_iff, addr] at new
      simpa only [ite_true] using new
    · simp only [ite_eq_right eq]
      rw [← unchanged (v.loc j) (fun same => eq (loc_inj ok.1 same)) ?_]
      · exact ok.2 j hj
      · rw [ok.2 j hj]; rfl
  · intro l off
    exact unchanged l (fun same => off ⟨i, hi, Eq.symm same⟩)

def advance (xs : Nat → UInt32) (d : UInt32) (i : Nat) (j : Nat) :=
  if j < i then xs j + d else xs j

theorem add_rule (v : View) (d : UInt32) (owned : Bool) (xs : Nat → UInt32)
    (p : Policy) (hist : History) :
    Rule (add.denote (v.args d)) p (v.cells owned xs)
      (fun _ _ => v.cells owned (fun j => xs j + d)) hist := by
  intro h pre
  unfold add
  sys_wp
  sys_loop (fun i _ heap _ => (v.cells owned (advance xs d i)).holds heap ∧
    Preserves (.exclusive v.contains) h heap)
  · have init : advance xs d 0 = xs := by funext j; simp [advance]
    rw [init]
    exact ⟨pre, Preserves.refl _ _⟩
  · rintro i hi _ heap events ⟨ok, frame⟩
    have get := load_point (at_point ok hi)
    obtain ⟨heap', put, after, changed⟩ := write ok hi (xs i + d)
    have eq : advance xs d (i + 1) = fun j => if j = i then xs i + d else advance xs d i j := by
      funext j
      by_cases same : j = i
      · subst j; simp [advance]
      · simp [advance, same, show j < i + 1 ↔ j < i by omega]
    sys_wp
    refine ⟨_, _, get, _, ?_, ?_, frame.trans changed⟩
    · simp only [advance, Nat.lt_irrefl, ite_false]
      exact put
    · rw [eq]
      exact after
  · rintro _ heap events ⟨ok, changed⟩
    change (v.cells owned (advance xs d v.count.toNat)).holds heap at ok
    exact ⟨⟨ok.1, fun j hj => by simpa only [advance, hj, ite_true] using ok.2 j hj⟩, changed⟩

end
end Sys.Sep.View
