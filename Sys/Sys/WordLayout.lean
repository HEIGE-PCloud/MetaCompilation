module
public import Sys.IntCodec
public import Sys.Storage
public import Sys.Syntax
public import Sys.Safety

/-! Canonical word storage for handle-free values. The layout is inferred
from the explicit representation and computes code at construction time. -/
open MetaCompilation.Runtime

namespace Sys
open Sys.Storage
@[expose] public section

inductive WordLayout : Ty → Type where
  | integer (k : IntKind) (words : WordLayout k.codec.shape) : WordLayout (.int k)
  | word : WordLayout .u32
  | flag : WordLayout .bool
  | unit : WordLayout .unit
  | pair (l : WordLayout a) (r : WordLayout b) : WordLayout (.prod a b)

namespace WordLayout

macro "sys_word_layout" : tactic =>
  `(tactic| repeat' first | exact .word | exact .flag | exact .unit
                           | apply WordLayout.pair | apply WordLayout.integer)

def ofType (α : Type) [Representation α]
    (layout : WordLayout (reprTy α) := by sys_word_layout) :=
  layout

def width : WordLayout t → Nat
  | .integer _ words => words.width
  | .word | .flag => 1
  | .unit => 0
  | .pair l r => l.width + r.width

def Encoded : WordLayout t → Value t → Cells → Nat → Prop
  | .integer k words, x, f, i => words.Encoded (k.codec.encode x) f i
  | .word, x, f, i => f i = some x.toBitVec
  | .flag, x, f, i => f i = some (if x then 1 else 0)
  | .unit, _, _, _ => True
  | .pair l r, x, f, i => l.Encoded x.1 f i ∧ r.Encoded x.2 f (i + l.width)

def Holds (l : WordLayout t) (s : Slice) (i : UInt32) (x : Value t) (h : Heap) :=
  i.toNat + l.width ≤ s.size.toNat ∧ ∃ own f, Raw s h own f ∧ l.Encoded x f i.toNat

def Outside (f g : Cells) (start width : Nat) :=
  ∀ j, j < start ∨ start + width ≤ j → g j = f j

theorem Encoded.stable {l : WordLayout t} {x : Value t} (ok : l.Encoded x f i)
    (same : ∀ j, i ≤ j → j < i + l.width → g j = f j) : l.Encoded x g i := by
  induction l generalizing i with
  | integer _ _ ih => exact ih ok same
  | word | flag => exact (same i (by omega) (by simp [width])).trans ok
  | unit => trivial
  | pair l r left right =>
    simp only [width] at same
    exact ⟨left ok.1 (fun j lo hi => same j lo (by omega)),
      right ok.2 (fun j lo hi => same j (by omega) (by omega))⟩

def advance (n : Nat) : Program [.u32] .u32 :=
  .ret (.add (.var .here) (.const (UInt32.ofNat n)))

theorem advance_exact {s : Slice} {i : UInt32} (bound : i.toNat + n ≤ s.size.toNat) :
    (i + UInt32.ofNat n).toNat = i.toNat + n := by
  have := s.size.toNat_lt
  rw [UInt32.toNat_add, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (show n < 2^32 by omega),
    Nat.mod_eq_of_lt (by omega)]

def load : WordLayout t → Program [.slice, .u32] t
  | .integer k words =>
    .bind (.call words.load (.cons .here (.cons (.there .here) .nil)))
      (.ret (k.codec.join (.var .here)))
  | .word => sys% (s : Slice, i : UInt32) do get s i
  | .unit => sys% (s : Slice, i : UInt32) do return ()
  | .flag => sys% (s : Slice, i : UInt32) do
      let value ← get s i
      return value == 1
  | .pair l r =>
    let left := l.load
    let right := r.load
    let next := advance l.width
    sys% (s : Slice, i : UInt32) do
      let x ← call left s i
      let j ← call next i
      let y ← call right s j
      return (x, y)

def store : WordLayout t → Program [.slice, .u32, t] .unit
  | .integer k words =>
    .bind (.ret (k.codec.split (.var (.there (.there .here)))))
      (.call words.store (.cons (.there .here) (.cons (.there (.there .here)) (.cons .here .nil))))
  | .word => sys% (s : Slice, i : UInt32, x : UInt32) do set s i x
  | .unit => sys% (s : Slice, i : UInt32, x : Unit) do return ()
  | .flag => sys% (s : Slice, i : UInt32, x : Bool) do
      if x then set s i 1 else set s i 0
  | @pair a b l r =>
    let left := l.store
    let right := r.store
    let next := advance l.width
    letI : Representation (Value (.prod a b)) := .direct (.prod a b)
    sys% (s : Slice, i : UInt32, x : Value (.prod a b)) do
      let u := fst x
      let v := snd x
      call left s i u
      let j ← call next i
      call right s j v

end WordLayout
end
end Sys
