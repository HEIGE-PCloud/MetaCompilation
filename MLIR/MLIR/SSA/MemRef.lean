module
public import MLIR.SSA.Core
public import MLIR.Semantics
public import MetaCompilation.Runtime.Atomic

open MetaCompilation.Runtime

namespace MLIR.SSA
@[expose] public section

def atomicMnemonic : Atomic → String
  | .fetchOr => "ori"
  | .exchange => "assign"


def View.vector (base : Ref) (n : Nat) : View := ⟨base, [n], 0, []⟩

namespace MemRef

abbrev vector := Ty.memref [none]

def matchesShape : Shape → List Nat → Bool
  | [], [] => true
  | d :: ds, n :: ns => (d.all (fun x => x.toNat == n)) && matchesShape ds ns
  | _, _ => false

def contiguous : List Nat → List Nat
  | [] => []
  | _ :: ns => ns.prod :: contiguous ns

/-- Ranks are small. Structural insertion keeps concrete layouts reducible in proofs. -/
def insertAxis (a : Nat × Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [a]
  | b :: bs => if a.2 ≤ b.2 then a :: b :: bs else b :: insertAxis a bs

/-- Positive, non-overlapping strides, including padded rows and permutations.
Sort axes by stride and bound each inner span before adding an outer axis. -/
def span (axes : List (Nat × Nat)) : Option Nat :=
  (axes.foldr insertAxis []).foldlM (fun used (n, stride) =>
    if stride = 0 ∨ (1 < n ∧ stride < used) then none
    else some (used + (n - 1) * stride)) 1

def validLayout (v : View) (l : Layout) (capacity : Nat) : Bool :=
  match l with
  | .identity => v.offset == 0 && v.strides.isEmpty && v.sizes.prod ≤ capacity
  | .strided =>
    v.sizes.length == v.strides.length &&
    match span (v.sizes.zip v.strides) with
    | none => false
    | some size => v.offset + (if v.sizes.contains 0 then 0 else size) ≤ capacity

def resolve (t : Target) (s : Shape) (l : Layout) (v : View) (h : Heap) :
    Except Fault Buffer := do
  let some b := h[v.base.id]?.join | .error .invalidRef
  if !matchesShape s v.sizes then .error .wrongSize
  else if !validLayout v l b.size.toNat then .error .invalidLayout
  else if 4 * b.size.toNat ≥ t.limit || (v.sizes ++ v.strides).any (· ≥ t.limit) then
    .error .indexOverflow
  else .ok b

def indices (s : Shape) := s.map fun _ => Ty.index

def subscripts {t : Target} : (s : Shape) → Vals t (indices s) → List Nat
  | [], .nil => []
  | _ :: ds, .cons i is => i.toNat :: subscripts ds is

def address (v : View) (l : Layout) (is : List Nat) : Except Fault Nat :=
  let strides := if l = .identity then contiguous v.sizes else v.strides
  if is.length = v.sizes.length ∧ (is.zip v.sizes).all (fun (i, n) => i < n) then
    .ok (v.offset + (is.zipWith (· * ·) strides).sum)
  else .error .outOfBounds

def dim (s : Shape) (l := Layout.identity) : Op t [.memref s l, .index] [.index] :=
  .simple (fun ᵖ[v, i] h => do
    let _ ← resolve t s l v h
    let some n := v.sizes[i.toNat]? | .error .outOfBounds
    return (ᵖ[BitVec.ofNat t.bits n], h))
    fun xs => "memref.dim " ++ operands xs ++ " : " ++ Ty.text (.memref s l)

def load (s : Shape) (l := Layout.identity) : Op t (.memref s l :: indices s) [word] :=
  .simple (fun (.cons v is) h => do
    let b ← resolve t s l v h
    let j ← address v l (subscripts s is)
    let (x, h') ← Heap.load b.size v.base (BitVec.ofNat 64 j) h
    return (ᵖ[x], h'))
    fun (.cons a is) => s!"memref.load {a}[{operands is}] : " ++ Ty.text (.memref s l)

/-- A load at a resolved, initialized slot preserves the whole heap. -/
theorem load_ok {v : View} {h : Heap} {b : Buffer} {j : Nat} {x : Word}
    (s : Shape) (is : Vals t (indices s)) (valid : resolve t s l v h = .ok b)
    (addr : address v l (subscripts s is) = .ok j) (live : h[v.base.id]?.join = some b)
    (bound : j < b.size.toNat) (cell : b.cell j = some x) (run) :
    (load (t := t) s l).eval (.cons v is) run h = .ok (ᵖ[x], h) := by
  have small : j < 2^64 := by have := b.size.toNat_lt; omega
  change (do
    let a ← resolve t s l v h
    let k ← address v l (subscripts s is)
    let (y, h') ← Heap.load a.size v.base (BitVec.ofNat 64 k) h
    pure ((ᵖ[y] : Vals t [word]), h')) = _
  simp only [valid, addr, Heap.load, Heap.lookup, live, ↓reduceIte, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt small, bound, cell, bind, Except.bind, pure, Except.pure]

def store (s : Shape) (l := Layout.identity) : Op t (word :: .memref s l :: indices s) [] :=
  .simple (fun (.cons x (.cons v is)) h => do
    let b ← resolve t s l v h
    let j ← address v l (subscripts s is)
    let (_, h') ← Heap.store b.size v.base (BitVec.ofNat 64 j) x h
    return (.nil, h'))
    fun (.cons x (.cons a is)) => s!"memref.store {x}, {a}[{operands is}] : " ++ Ty.text (.memref s l)

abbrev window := Ty.memref [none] .strided

/-- A checked rank-one subview. Restrict both strides to one in this
fragment. Dynamic stride operands keep the descriptor type uniform. -/
def subview (l : Layout) : Op t [.memref [none] l, .index, .index, .index] [window] :=
  .simple (fun ᵖ[v, start, count, stride] h => do
    let _ ← resolve t [none] l v h
    let [n] := v.sizes | .error .wrongSize
    if stride.toNat ≠ 1 ∨ (l = .strided ∧ v.strides ≠ [1]) then .error .invalidLayout
    else if start.toNat + count.toNat > n then .error .outOfBounds
    else return (ᵖ[⟨v.base, [count.toNat], v.offset + start.toNat, [1]⟩], h))
    fun ᵖ[v, start, count, stride] =>
      s!"memref.subview {v}[{start}] [{count}] [{stride}] : " ++
        Ty.text (.memref [none] l) ++ " to " ++ Ty.text window

def rmw (kind : Atomic) : Op t [word, vector, .index] [word] :=
  .simple (fun ᵖ[arg, s, i] h => do
    let (ᵖ[old], mid) ← (load (t := t) [none]).eval ᵖ[s, i] (fun k => k.elim0) h
    let (_, after) ← (store (t := t) [none]).eval ᵖ[kind.update old arg, s, i] (fun k => k.elim0) mid
    return (ᵖ[old], after))
    fun ᵖ[arg, s, i] => s!"memref.atomic_rmw {atomicMnemonic kind} {arg}, {s}[{i}] : (i32, memref<?xi32>) -> i32"

def alloc : Op t [.index] [vector] :=
  .simple (fun ᵖ[n] h => do
    if n.toNat ≥ 2^32 ∨ 4 * n.toNat ≥ t.limit then .error .indexOverflow
    else
      let (base, h') ← Heap.alloc (UInt32.ofNat n.toNat) h
      return (ᵖ[View.vector base n.toNat], h'))
    fun ᵖ[n] => s!"memref.alloc({n}) : memref<?xi32>"

def dealloc : Op t [vector] [] :=
  .simple (fun ᵖ[v] h => do
    let b ← resolve t [none] .identity v h
    let (_, h') ← Heap.dealloc b.size v.base h
    return (.nil, h'))
    fun ᵖ[v] => s!"memref.dealloc {v} : memref<?xi32>"

end MemRef
end
end MLIR.SSA
