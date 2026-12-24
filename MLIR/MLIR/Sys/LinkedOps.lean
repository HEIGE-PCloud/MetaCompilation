module
public import MLIR.Sys.Linked
public import MLIR.Sys.Syntax
public import MLIR.Sys.Automation

namespace MLIR.Sys.Linked
open MLIR.Sys.Sep
@[expose] public section

def reverse := sys% (arena : Slice, len : UInt32) do
  let result ← fold len 0 fun i prev => do
    let p ← get arena 0
    let next ← get arena (p + 1)
    set arena (p + 1) prev
    set arena 0 next
    return p
  set arena 0 result

def digest := sys% (arena : Slice, len : UInt32) do
  let start ← get arena 0
  let result ← fold len 0 fun i acc => do
    let p ← get arena 0
    let x ← get arena p
    let next ← get arena (p + 1)
    set arena 0 next
    return acc * 31 + x
  set arena 0 start
  return result

def Models (s : Slice) (h : Heap) (xs : List Node) : Prop :=
  (atWord s 0 (head xs)).holds h ∧ (chain s xs).holds h

def footprint (s : Slice) (xs : List Node) : Permission :=
  .exclusive fun l => l = ⟨s.base, 0⟩ ∨ (chain s xs).perm.read l

theorem rootWrite (s : Slice) (xs : List Node) :
    (footprint s xs).write ⟨s.base, (0 : UInt32).toNat⟩ := Or.inl rfl

private def reversing (s : Slice) (h : Heap) (hist : History) (xs : List Node)
    (i : Nat) : Post UInt32 := fun acc mid events =>
  ∃ (done rest : List Node), xs = done.reverse ++ rest ∧ done.length = i ∧
    acc = head done ∧ (atWord s 0 (head rest)).holds mid ∧
    ((chain s rest).sep (chain s done)).holds mid ∧ Frame s h mid ∧ Preserves (footprint s xs) h mid ∧ events = hist

def reverseSpec (xs : List Node) (policy : Policy) : Contract reverse policy where
  pre := fun ρ h _ => Models (ρ .here) h xs ∧ (ρ (.there .here)).toNat = xs.length
  post := fun ρ h hist _ after events =>
    Models (ρ .here) after xs.reverse ∧ Frame (ρ .here) h after ∧
    Preserves (footprint (ρ .here) xs) h after ∧ events = hist
  correct := by
    rintro ρ h hist ⟨⟨root, nodes⟩, len⟩
    unfold reverse
    sys_wp
    rw [len]
    sys_loop (reversing (ρ .here) h hist xs)
    · refine ⟨[], xs, rfl, rfl, rfl, root, ?_, Frame.refl .., Preserves.refl _ _, rfl⟩
      rwa [chain, Assertion.sep_emp]
    · rintro i hi acc mid events ⟨done, rest, parts, count, rfl, cursor, both, frame, kept, rfl⟩
      cases rest with
      | nil => simp [parts, count] at hi
      | cons x tail =>
        obtain ⟨_, _, link⟩ := node_iff.mp both.2.1.2.1
        obtain ⟨_, _, store, write, start, pushed, linkWrite, headerWrite⟩ := flip cursor both
        sys_wp
        refine ⟨_, _, load_point cursor, _, _, load_point link, _, store, _, write,
          x :: done, tail, ?_, ?_, rfl, start, pushed,
          frame.trans (linkWrite.toFrame.trans headerWrite.toFrame),
          kept.trans ((linkWrite.inside ?_).trans (headerWrite.inside (rootWrite ..))), rfl⟩
        · simp [List.reverse_cons, parts]
        · simp [count]
        · exact Or.inr (chain_read.mpr ⟨x, by simp [parts], Or.inr rfl⟩)
    · rintro acc mid events ⟨done, rest, parts, count, rfl, cursor, both, frame, kept, rfl⟩
      have empty : rest = [] := by
        apply List.eq_nil_of_length_eq_zero
        have eq := congrArg List.length parts
        simp only [List.length_append, List.length_reverse] at eq
        omega
      subst rest
      have result : xs.reverse = done := by simp [parts]
      obtain ⟨_, step, start, update⟩ := putRoot cursor (head done)
      rw [result]
      exact ⟨_, step, ⟨start, update.root both.2.2⟩, frame.trans update.toFrame,
        kept.trans (update.inside (rootWrite ..)), rfl⟩

def checksum (ws : List UInt32) := ws.foldl (fun acc x => acc * 31 + x) 0

private def header (s : Slice) : Permission :=
  .exclusive (· = ⟨s.base, 0⟩)

private theorem restored (effect : Preserves (header s) h h')
    (before : (atWord s 0 x).holds h) (after : (atWord s 0 x).holds h') :
    Preserves .empty h h' := by
  intro l _ live
  by_cases root : l = ⟨s.base, 0⟩
  · subst l
    exact (point_iff.mp before).trans (point_iff.mp after).symm
  exact effect l root live

def digestSpec (xs : List Node) (policy : Policy) : Contract digest policy where
  pre := fun ρ h _ => Models (ρ .here) h xs ∧ (ρ (.there .here)).toNat = xs.length
  post := fun ρ h hist result after events =>
    result = checksum (xs.map Node.value) ∧ Models (ρ .here) after xs ∧
    Frame (ρ .here) h after ∧ Preserves .empty h after ∧ events = hist
  correct := by
    rintro ρ h hist ⟨⟨root, nodes⟩, len⟩
    let s := ρ .here
    unfold digest
    sys_wp
    refine ⟨_, _, load_point root, ?_⟩
    rw [len]
    sys_loop (fun i acc mid events =>
      (atWord s 0 (head (xs.drop i))).holds mid ∧ (chain s xs).holds mid ∧
      acc = checksum ((xs.take i).map Node.value) ∧ Frame s h mid ∧ Preserves (header s) h mid ∧ events = hist)
    · exact ⟨root, nodes, rfl, Frame.refl .., Preserves.refl _ _, rfl⟩
    · rintro i hi _ mid events ⟨cursor, allNodes, rfl, frame, kept, rfl⟩
      have suffix := chain_tail allNodes i
      rw [List.drop_eq_getElem_cons hi] at cursor suffix
      obtain ⟨_, value, link⟩ := node_iff.mp suffix.2.1
      obtain ⟨_, write, next, update⟩ := putRoot cursor (head (xs.drop (i+1)))
      sys_wp
      refine ⟨_, _, load_point cursor, _, _, load_point value, _, _, load_point link,
        _, write, next, update.root allNodes, ?_, frame.trans update.toFrame,
        kept.trans (update.inside rfl)⟩
      have lt : i < (xs.map Node.value).length := by simpa using hi
      simp only [List.take_succ_eq_append_getElem lt, List.getElem_map, checksum, List.foldl_append]
      rfl
    · rintro acc mid events ⟨cursor, allNodes, rfl, frame, kept, rfl⟩
      obtain ⟨_, write, start, update⟩ := putRoot cursor (head xs)
      rw [List.take_length]
      exact ⟨_, write, rfl, ⟨start, update.root allNodes⟩, frame.trans update.toFrame,
        restored (kept.trans (update.inside rfl)) root start, rfl⟩


end
end MLIR.Sys.Linked
