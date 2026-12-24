module

public import Sys.Transpose

/-! An external schedule proposal chooses two lane permutations. The
checker reconstructs a certificate for the fixed scalar transpose contract
before the proposed code is eligible for emission or benchmarking. -/
open MetaCompilation.Runtime

namespace Sys.GPU.Search
@[expose] public section

inductive Order where
  | xy | yx
  deriving DecidableEq

def Order.axes : Order → Access
  | .xy => ⟨.x, .y⟩
  | .yx => ⟨.y, .x⟩

def Order.view : Order → Lane → Lane
  | .xy => Lane.peer
  | .yx => id

theorem Order.involutive (o : Order) (l : Lane) : o.view (o.view l) = l := by
  cases o <;> rfl

theorem Order.launched (o : Order) (l : Lane) :
    (o.view l).launched m n ↔ l.launched m n := by cases o <;> rfl

theorem Order.row (o : Order) (l : Lane) :
    o.axes.row l = transpose.load.row (o.view l) := by cases o <;> rfl

theorem Order.col (o : Order) (l : Lane) :
    o.axes.col l = transpose.load.col (o.view l) := by cases o <;> rfl

theorem Order.cell (o : Order) (l : Lane) :
    o.axes.cell l = transpose.load.cell (o.view l) := by cases o <;> rfl

theorem Order.injective (o : Order) {u v : Lane} (eq : o.view u = o.view v) : u = v := by
  rw [← o.involutive u, ← o.involutive v, eq]

def plan (read write : Order) : Tile := ⟨read.axes, write.axes⟩

theorem safe (read write : Order) : Safe (plan read write) where
  loadBound := fun _ _ _ h => Matrix.row_bound h.1 h.2
  storeBound := by
    intro l m n h
    rw [Nat.mul_comm]
    exact Matrix.row_bound h.2 h.1
  sharedSingleWriter := by
    intro u v eq
    simp only [plan, Order.cell] at eq
    exact read.injective (transpose_safe.sharedSingleWriter _ _ eq)
  outputSingleWriter := by
    intro u v m n a b eq
    apply write.injective
    have lu : transpose.store.active (write.view u).peer m n := by
      simp only [plan, Access.active, Order.row, Order.col] at a
      exact a
    have lv : transpose.store.active (write.view v).peer m n := by
      simp only [plan, Access.active, Order.row, Order.col] at b
      exact b
    simp only [plan, destination, Order.row, Order.col] at eq
    have same := transpose_safe.outputSingleWriter _ _ m n lu lv eq
    simpa only [Lane.peer_peer] using congrArg Lane.peer same
  initialized := by
    intro l m n launch active
    refine ⟨read.view (write.view l), ?_, ?_, ?_⟩
    · simpa only [Order.launched] using launch
    · simpa only [plan, Access.active, Order.row, Order.col, Order.involutive] using active
    · simp only [plan, Order.cell, Order.involutive]
  refines := by
    intro m n src shared dst stage written i j hi hj
    have launch : (owner i j).launched m n := by
      simp only [Lane.launched, owner, blocks]
      omega
    let l := (owner i j).peer
    have row : transpose.load.row l = i := (owner_coords i j).1
    have col : transpose.load.col l = j := (owner_coords i j).2
    have live (a : Order) : (a.view l).launched m n := (a.launched _).mpr launch
    have active (a : Order) : a.axes.active (a.view l) m n := by
      simp only [Access.active, Order.row, Order.col, Order.involutive, row, col, hi, hj, and_self]
    have load := stage _ (live read) (active read)
    have store := written _ (live write) (active write)
    simp only [plan, source, destination, Order.row, Order.col, Order.cell,
      Order.involutive, row, col] at load store
    exact Option.some.inj (store.symm.trans load)

/-- Untrusted input is data. A proposal contains neither a proof nor an
expression that can be elaborated as Lean code. -/
def parse : String → Option Order
  | "xy" => some .xy
  | "yx" => some .yx
  | _ => none

def check (load store : String) : Option Kernel := do
  let r ← parse load
  let w ← parse store
  return ⟨plan r w, safe r w⟩

/-- Acceptance respects both submitted orders. The checker cannot silently
replace a rejected candidate by the baseline. Kernel.agrees separately
establishes the result for every certified schedule. -/
theorem faithful {read write : String} {k : Kernel} (ok : check read write = some k) :
    ∃ r w, parse read = some r ∧ parse write = some w ∧ k.tile = plan r w := by
  cases hr : parse read <;> cases hw : parse write <;> simp [check, hr, hw] at ok ⊢
  subst k
  rfl

example : (check "yx" "xy").isSome := by decide
example : check "xx" "xy" = none := rfl
example : check "yx" "yy" = none := rfl

end
end Sys.GPU.Search
