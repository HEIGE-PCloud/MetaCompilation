module

public import MLIR.IR

open MetaCompilation.Runtime

namespace MLIR
@[expose] public section

abbrev Value : Ty → Type
  | .i1 => Bool
  | .i32 => Word
  | .index => Index
  | .memref _ => Ref

abbrev Inputs := Env Value

def Op.evalWith (mem : MemoryModel σ) (ρ : Inputs Γ) : Op Γ t → σ → Except Fault (Value t × σ)
  | .const x => fun h => .ok (x.toBitVec, h)
  | .index x => fun h => .ok (BitVec.ofNat 64 x.toNat, h)
  | .add x y => fun h => .ok ((ρ x : Word) + ρ y, h)
  | .divu x y => fun h =>
    if (ρ y : Word) = 0 then .error .divisionByZero else .ok ((ρ x : Word) / ρ y, h)
  | .ult x y => fun h => .ok (decide ((ρ x : Index).toNat < (ρ y : Index).toNat), h)
  | .alloc n => mem.alloc n
  | .load (n := n) a i => mem.load n (ρ a) (ρ i)

/-- Only the taken path runs. Faults stop execution at the offending operation. -/
def Block.evalWith (mem : MemoryModel σ) (p : Block Γ) (ρ : Inputs Γ) (h : σ) :
    Except Fault (Word × σ) :=
  match p with
  | .ret x => .ok (ρ x, h)
  | .letE op body => do
    let (x, h') ← op.evalWith mem ρ h
    body.evalWith mem (Env.push ρ x) h'
  | .store (n := n) x a i body => do
    let (_, h') ← mem.store n (ρ a) (ρ i) (ρ x) h
    body.evalWith mem ρ h'
  | .dealloc (n := n) a body => do
    let (_, h') ← mem.dealloc n (ρ a) h
    body.evalWith mem ρ h'
  | .branch c yes no => if ρ c = true then yes.evalWith mem ρ h else no.evalWith mem ρ h

abbrev Op.eval (ρ : Inputs Γ) (op : Op Γ t) : Exec (Value t) :=
  op.evalWith Heap.model ρ

abbrev Block.eval (p : Block Γ) (ρ : Inputs Γ) : Exec Word :=
  p.evalWith Heap.model ρ

end
end MLIR
