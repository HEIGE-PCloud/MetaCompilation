module

/-! A single-block, structured fragment of MLIR. An `if` in tail position
yields the function's result on either path. All memrefs have identity layout. -/
namespace MLIR
@[expose] public section

inductive Ty where
  | i1 | i32 | index
  | memref (size : UInt32)
  deriving DecidableEq, Repr

abbrev Context := List Ty

/-- The newest SSA value is at the head of the context. -/
inductive Var {α : Type} : List α → α → Type where
  | here : Var (t :: Γ) t
  | there : Var Γ t → Var (u :: Γ) t

/-- Operations with one result. No overflow flags on integer addition. -/
inductive Op (Γ : Context) : Ty → Type where
  | const (x : UInt32) : Op Γ .i32
  | index (x : UInt32) : Op Γ .index
  | add (x y : Var Γ .i32) : Op Γ .i32
  | divu (x y : Var Γ .i32) : Op Γ .i32
  | ult (x y : Var Γ .index) : Op Γ .i1
  | alloc (n : UInt32) : Op Γ (.memref n)
  | load (a : Var Γ (.memref n)) (i : Var Γ .index) : Op Γ .i32

/-- Stores and deallocations produce no SSA results. Branch-local bindings
are scoped to that branch. The only terminator returns an i32. -/
inductive Block : Context → Type where
  | ret (x : Var Γ .i32) : Block Γ
  | letE (op : Op Γ t) (body : Block (t :: Γ)) : Block Γ
  | store (x : Var Γ .i32) (a : Var Γ (.memref n)) (i : Var Γ .index)
      (body : Block Γ) : Block Γ
  | dealloc (a : Var Γ (.memref n)) (body : Block Γ) : Block Γ
  | branch (cond : Var Γ .i1) (yes no : Block Γ) : Block Γ

/-- One typed interpretation of each variable. Used for both values and SSA names. -/
abbrev Env (F : Ty → Type) (Γ : Context) := ∀ {t}, Var Γ t → F t

def Env.empty : Env F [] := fun v => nomatch v

def Env.push (ρ : Env F Γ) (x : F t) : Env F (t :: Γ)
  | _, .here => x
  | _, .there v => ρ v

end
end MLIR
