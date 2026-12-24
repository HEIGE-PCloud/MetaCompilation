module
public import Sys.HashMemory

open MetaCompilation.Runtime

namespace Sys.Hash
@[expose] public section

def unpack := sys% (b : Image) do
  let used := field Image.used b
  if used == 0 then
    return make Bucket.empty
  else
    let k := field Image.k b
    let x := field Image.x b
    if used == 1 then
      return make Bucket.one k x
    else
      return make Bucket.two k x (field Image.l b) (field Image.y b)

def pack := sys% (b : Bucket) do
  match b with
  | Bucket.empty => return make Image.mk 0 0 0 0 0
  | Bucket.one k x => return make Image.mk 1 k x 0 0
  | Bucket.two k x l y => return make Image.mk 2 k x l y

def find := sys% (b : Bucket, key : UInt32) do
  match b with
  | Bucket.empty => return none UInt32
  | Bucket.one k x =>
    if key == k then return some x else return none UInt32
  | Bucket.two k x l y =>
    if key == k then
      return some x
    else
      if key == l then return some y else return none UInt32

def insert := sys% (b : Bucket, key : UInt32, value : UInt32) do
  match b with
  | Bucket.empty => return some (make Bucket.one key value)
  | Bucket.one k x =>
    if key == k then
      return some (make Bucket.one k value)
    else
      return some (make Bucket.two k x key value)
  | Bucket.two k x l y =>
    if key == k then
      return some (make Bucket.two k value l y)
    else
      if key == l then return some (make Bucket.two k x l value) else return none Bucket

def remove := sys% (b : Bucket, key : UInt32) do
  match b with
  | Bucket.empty => return make Bucket.empty
  | Bucket.one k x =>
    if key == k then return make Bucket.empty else return make Bucket.one k x
  | Bucket.two k x l y =>
    if key == k then
      return make Bucket.one l y
    else
      if key == l then return make Bucket.one k x else return b

def unpackSpec (b : Bucket) (p : Policy) : Contract unpack p where
  pre := fun ρ _ _ => ρ .here = Representation.pack b.image
  post := fun _ h hist r h' events => r = Representation.pack b ∧ h' = h ∧ events = hist
  correct := by
    intro ρ h hist eq
    unfold unpack Image.used.sysField Image.k.sysField Image.x.sysField Image.l.sysField Image.y.sysField
    unfold Bucket.two.sysBuild Expr.inr
    simp only [Program.denote, pure_bind, Expr.eval, Env.push, eq]
    cases b <;> apply triple_pure <;> exact ⟨rfl, rfl, rfl⟩

def packSpec (b : Bucket) (p : Policy) : Contract pack p where
  pre := fun ρ _ _ => ρ .here = Representation.pack b
  post := fun _ h hist r h' events => r = Representation.pack b.image ∧ h' = h ∧ events = hist
  correct := by
    intro ρ h hist eq
    unfold pack
    cases b
    · rw [Bucket.empty.sysMatch_denote ρ (.var .here) _ _ _ eq]
      exact triple_pure ⟨rfl, rfl, rfl⟩
    · rename_i k x
      rw [Bucket.one.sysMatch_denote ρ (.var .here) _ _ _ _ _ eq]
      exact triple_pure ⟨rfl, rfl, rfl⟩
    · rename_i k x l y
      rw [Bucket.two.sysMatch_denote ρ (.var .here) _ _ _ _ _ _ _ eq]
      exact triple_pure ⟨rfl, rfl, rfl⟩

-- All three operations make the same decisions about key equality.
local macro "bucket_key " env:ident k:ident : tactic => `(tactic|
  (constructor
   · intro hit
     change $env (.there .here) = $k at hit
     rw [ite_eq_left hit]
     rfl
   intro miss
   change $env (.there .here) ≠ $k at miss
   rw [ite_eq_right miss]
   try rfl))

local macro "bucket_cases " env:ident h:ident b:ident model:ident : tactic => `(tactic|
  (cases ($b) with
   | empty =>
     rw [Bucket.empty.sysMatch_denote $env (.var .here) _ _ _ $h]
     exact triple_pure ⟨rfl, rfl, rfl⟩
   | one k x =>
     rw [Bucket.one.sysMatch_denote $env (.var .here) _ _ _ _ _ $h]
     simp only [Arm.binders]
     sys_wp
     simp only [$model:term]
     bucket_key $env k
   | two k x l y =>
     rw [Bucket.two.sysMatch_denote $env (.var .here) _ _ _ _ _ _ _ $h]
     simp only [Arm.binders]
     sys_wp
     simp only [$model:term]
     bucket_key $env k
     bucket_key $env l
     all_goals exact $h))

def findSpec (b : Bucket) (p : Policy) : Contract find p where
  pre := fun ρ _ _ => ρ .here = Representation.pack b
  post := fun ρ h hist r h' events =>
    r = Representation.pack (b.lookup (ρ (.there .here))) ∧ h' = h ∧ events = hist
  correct := by
    intro ρ h hist eq
    unfold find
    bucket_cases ρ eq b Bucket.lookup

def insertSpec (b : Bucket) (p : Policy) : Contract insert p where
  pre := fun ρ _ _ => ρ .here = Representation.pack b
  post := fun ρ h hist r h' events =>
    r = Representation.pack (b.put (ρ (.there .here)) (ρ (.there (.there .here)))) ∧
      h' = h ∧ events = hist
  correct := by
    intro ρ h hist eq
    unfold insert
    bucket_cases ρ eq b Bucket.put

def removeSpec (b : Bucket) (p : Policy) : Contract remove p where
  pre := fun ρ _ _ => ρ .here = Representation.pack b
  post := fun ρ h hist r h' events =>
    r = Representation.pack (b.erase (ρ (.there .here))) ∧ h' = h ∧ events = hist
  correct := by
    intro ρ h hist eq
    unfold remove
    bucket_cases ρ eq b Bucket.erase

end
end Sys.Hash
