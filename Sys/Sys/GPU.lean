module

public import Sys.MatrixModel

/-! Tiled transpose. Each workgroup owns a private 16 by 16 array.
A pass executes a guarded transfer in every lane. All lanes reach the
barrier, including the ones outside the matrix on an edge tile. -/
open MetaCompilation.Runtime

namespace Sys.GPU
open Matrix
@[expose] public section

def blocks (n : Nat) := (n + 15) / 16

structure Lane where
  bx : Nat
  byIdx : Nat
  x : Fin 16
  y : Fin 16

def Lane.launched (l : Lane) (m n : Nat) := l.bx < blocks n ∧ l.byIdx < blocks m

def Lane.peer (l : Lane) : Lane := {l with x := l.y, y := l.x}

@[simp] theorem Lane.peer_peer (l : Lane) : l.peer.peer = l := rfl

inductive Axis where
  | x | y

def Axis.coord (a : Axis) (l : Lane) : Nat := match a with
  | .x => l.x.val
  | .y => l.y.val

/-- The workgroup tile is private to a single pair of block coordinates. -/
structure Cell where
  bx : Nat
  byIdx : Nat
  addr : Nat

structure Access where
  rowLane : Axis
  colLane : Axis

namespace Access

def row (a : Access) (l : Lane) := l.byIdx * 16 + a.rowLane.coord l
def col (a : Access) (l : Lane) := l.bx * 16 + a.colLane.coord l
def cell (a : Access) (l : Lane) : Cell :=
  ⟨l.bx, l.byIdx, a.rowLane.coord l * 16 + a.colLane.coord l⟩

def active (a : Access) (l : Lane) (m n : Nat) := a.row l < m ∧ a.col l < n

theorem cell_bound (a : Access) (l : Lane) : (a.cell l).addr < 256 := by
  rcases a with ⟨r, c⟩
  cases r <;> cases c <;> simp [cell, Axis.coord] <;> omega

end Access

/-- The barrier is structural. Neither pass can branch around it. -/
structure Tile where
  load : Access
  store : Access

def transpose : Tile := ⟨⟨.y, .x⟩, ⟨.x, .y⟩⟩

def source (t : Tile) (l : Lane) (n : Nat) := t.load.row l * n + t.load.col l
def destination (t : Tile) (l : Lane) (m : Nat) := t.store.col l * m + t.store.row l

/-- States after the first pass and barrier. No assumption about inactive
cells. Every active load must be visible to every lane of the workgroup. -/
def Staged (t : Tile) (m n : Nat) (src : Nat → UInt32) (shared : Cell → Option UInt32) :=
  ∀ l, l.launched m n → t.load.active l m n →
    shared (t.load.cell l) = some (src (source t l n))

def Written (t : Tile) (m n : Nat) (shared : Cell → Option UInt32) (dst : Nat → UInt32) :=
  ∀ l, l.launched m n → t.store.active l m n →
    shared (t.store.cell l) = some (dst (destination t l m))

structure Safe (t : Tile) : Prop where
  loadBound : ∀ l m n, t.load.active l m n → source t l n < m * n
  storeBound : ∀ l m n, t.store.active l m n → destination t l m < m * n
  sharedSingleWriter : ∀ u v, t.load.cell u = t.load.cell v → u = v
  outputSingleWriter : ∀ u v m n, t.store.active u m n → t.store.active v m n →
    destination t u m = destination t v m → u = v
  initialized : ∀ l m n, l.launched m n → t.store.active l m n →
    ∃ k, k.launched m n ∧ t.load.active k m n ∧ t.load.cell k = t.store.cell l
  refines : ∀ m n src shared dst, Staged t m n src shared → Written t m n shared dst →
    ∀ i j, i < m → j < n → dst (j * m + i) = src (i * n + j)

def owner (i j : Nat) : Lane :=
  ⟨j / 16, i / 16, ⟨i % 16, by omega⟩, ⟨j % 16, by omega⟩⟩

theorem owner_coords (i j : Nat) :
    transpose.store.row (owner i j) = i ∧ transpose.store.col (owner i j) = j := by
  simp [transpose, Access.row, Access.col, Axis.coord, owner]
  <;> omega

theorem transpose_safe : Safe transpose where
  loadBound := fun _ _ _ h => row_bound h.1 h.2
  storeBound := by
    intro l m n h
    rw [Nat.mul_comm]
    exact row_bound h.2 h.1
  sharedSingleWriter := by
    rintro ⟨bx, byIdx, x, y⟩ ⟨cx, cy, u, v⟩ eq
    simp [transpose, Access.cell, Axis.coord] at eq ⊢
    omega
  outputSingleWriter := by
    intro u v m n a b eq
    obtain ⟨e₁, e₂⟩ := row_unique b.1 a.1 eq
    cases u; cases v
    simp [transpose, Access.row, Access.col, Axis.coord] at e₁ e₂ ⊢
    omega
  initialized := fun l _ _ launch active => ⟨l.peer, launch, active, rfl⟩
  refines := by
    intro m n src shared dst staged written i j hi hj
    have launch : (owner i j).launched m n := by
      simp only [Lane.launched, owner, blocks]
      omega
    obtain ⟨r, c⟩ := owner_coords i j
    have active : transpose.store.active (owner i j) m n := ⟨by rwa [r], by rwa [c]⟩
    have load := staged (owner i j).peer launch active
    have store := written (owner i j) launch active
    have eq : dst (destination transpose (owner i j) m) =
        src (transpose.store.row (owner i j) * n + transpose.store.col (owner i j)) :=
      Option.some.inj (store.symm.trans load)
    simpa only [destination, r, c] using eq

def stagedMemory (n : Nat) (src : Nat → UInt32) (cell : Cell) : Option UInt32 :=
  some (src ((cell.byIdx * 16 + cell.addr / 16) * n + (cell.bx * 16 + cell.addr % 16)))

def sequential (m n : Nat) (src : Nat → UInt32) (offset : Nat) : UInt32 :=
  src (offset % m * n + offset / m)

/-- A concrete witness for both passes rules out a vacuous specification. -/
theorem execution (m n : Nat) (src : Nat → UInt32) :
    Staged transpose m n src (stagedMemory n src) ∧
    Written transpose m n (stagedMemory n src) (sequential m n src) := by
  have stage : Staged transpose m n src (stagedMemory n src) := by
    intro l _ _
    have y : (l.y.val * 16 + l.x.val) / 16 = l.y.val := by omega
    have x : (l.y.val * 16 + l.x.val) % 16 = l.x.val := by omega
    simp [stagedMemory, transpose, Access.cell, Axis.coord, y, x, source, Access.row, Access.col]
  refine ⟨stage, ?_⟩
  intro l launch active
  have row := active.1
  have eq := stage l.peer launch active
  change _ = some (src (transpose.store.row l * n + transpose.store.col l)) at eq
  rw [sequential, destination, Nat.mul_comm _ m, Nat.mul_add_mod, Nat.mod_eq_of_lt row,
      Nat.mul_add_div (by omega), Nat.div_eq_of_lt row, Nat.add_zero]
  exact eq

/-- Two distinct contiguous buffers. The input is initialized, the output
is writable and each descriptor holds exactly m*n words. The launch uses
blocks n by blocks m workgroups of 16 by 16 lanes. -/
structure Shape (m n : Nat) : Prop where
  rows : m < 2^32
  cols : n < 2^32
  words : m * n < 2^32

theorem Shape.exact {m n : Nat} (shape : Shape m n) (a : Access) (l : Lane)
    (launch : l.launched m n) :
    a.row l < 2^64 ∧ a.col l < 2^64 ∧ 4 * (m * n) < 2^64 := by
  obtain ⟨rows, cols, words⟩ := shape
  simp only [Lane.launched, blocks] at launch
  rcases a with ⟨r, c⟩
  cases r <;> cases c <;> simp only [Access.row, Access.col, Axis.coord] <;> omega

/-- Using y twice makes two lanes write to the same element on a 1×1 tile. -/
theorem bad_tile : ¬ Safe ⟨⟨.y, .x⟩, ⟨.y, .y⟩⟩ := by
  intro bad
  have eq := bad.outputSingleWriter ⟨0, 0, 0, 0⟩ ⟨0, 0, 1, 0⟩ 1 1
    (by constructor <;> decide) (by constructor <;> decide) rfl
  cases eq

structure Kernel where
  tile : Tile
  safe : Safe tile

def transposeKernel : Kernel := ⟨transpose, transpose_safe⟩

end
end Sys.GPU
