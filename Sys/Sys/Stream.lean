module

public import Sys.Function
public import Sys.Storage
public import Sys.Automation

/-! Online transformations with typed state. A step consumes one word and
may emit one word. Therefore a chunk can be compacted in its own buffer. -/
open MetaCompilation.Runtime

namespace Sys.Stream
@[expose] public section

abbrev Step (σ : Type) [Representation σ] :=
  PureFn (σ × UInt32) (σ × Option UInt32)

variable {σ : Type} [Representation σ]

def advance (f : Step σ) (acc : σ × List UInt32) (x : UInt32) : σ × List UInt32 :=
  let (state, output) := f.model (acc.1, x)
  (state, acc.2 ++ output.toList)

def run (f : Step σ) (initial : σ) (xs : List UInt32) :=
  xs.foldl (advance f) (initial, [])

def resume (f : Step σ) (acc : σ × List UInt32) (xs : List UInt32) :=
  let (state, output) := run f acc.1 xs
  (state, acc.2 ++ output)

private theorem snoc_induction {α : Type} {motive : List α → Prop} (xs : List α)
    (nil : motive []) (snoc : ∀ ys x, motive ys → motive (ys ++ [x])) : motive xs := by
  rw [← List.reverse_reverse xs]
  induction xs.reverse with
  | nil => exact nil
  | cons x ys ih => rw [List.reverse_cons]; exact snoc _ _ ih

theorem fold_resume (f : Step σ) (acc : σ × List UInt32) (xs : List UInt32) :
    xs.foldl (advance f) acc = resume f acc xs := by
  induction xs using snoc_induction with
  | nil => simp [resume, run]
  | snoc xs x ih =>
    rw [List.foldl_append, ih]
    simp [resume, run, advance, List.foldl_append, List.append_assoc]

theorem run_append (f : Step σ) (initial : σ) (xs ys : List UInt32) :
    run f initial (xs ++ ys) = resume f (run f initial xs) ys := by
  rw [run, List.foldl_append, fold_resume f _ ys]
  rfl

/-- Starting each chunk with the preceding final state is independent
of any partition, even with empty chunks and dropped bytes. -/
theorem run_chunks (f : Step σ) (initial : σ) (chunks : List (List UInt32)) :
    chunks.foldl (resume f) (initial, []) = run f initial chunks.flatten := by
  induction chunks using snoc_induction with
  | nil => rfl
  | snoc chunks xs ih =>
    simp only [List.foldl_append, ih, List.foldl_cons, List.foldl_nil, List.flatten_append,
      List.flatten_cons, List.flatten_nil, List.append_nil, run_append]

def map (fn : PureFn UInt32 UInt32) : Step Unit where
  program :=
    let transform := fn.program
    sys% (input : Unit × UInt32) do
      let y ← call transform (snd input)
      return ((), some y)
  model := fun (_, x) => ((), some (fn.model x))
  correct := by
    rintro ⟨_, x⟩ ρ h hist p eq
    sys_wp
    apply (fn.spec x p).use
    · simp only [Args.eval, Env.push, eq]; rfl
    rintro _ _ _ ⟨rfl, rfl, rfl⟩
    exact ⟨rfl, rfl, rfl⟩

theorem run_map (fn : PureFn UInt32 UInt32) (xs : List UInt32) :
    run (map fn) () xs = ((), xs.map fn.model) := by
  induction xs using snoc_induction with
  | nil => rfl
  | snoc xs x ih =>
    rw [run_append, ih]
    simp [resume, run, advance, map]

def chunk (f : Step σ) :=
  let transform := f.program
  sys% (data : Slice, initial : σ) do
    let n ← length data
    fold n (initial, 0) fun i acc => do
      let x ← get data i
      let next ← call transform (fst acc, x)
      match snd next with
      | none => return (fst next, snd acc)
      | some y =>
        set data (snd acc) y
        return (fst next, snd acc + 1)

/-- Only the compacted prefix has been overwritten. The unread suffix
still contains its original words, and the output cursor never overtakes it. -/
structure Progress (s : Slice) (h : Heap) (xs : List UInt32) (i : Nat)
    (out : List UInt32) (used : UInt32) (heap : Heap) : Prop where
  count : used.toNat = out.length
  behind : used.toNat ≤ i
  frame : Storage.Frame s h heap
  owner : heap[s.base.id]?.join.map Buffer.owned = h[s.base.id]?.join.map Buffer.owned
  contents : ∃ ys, s.Models heap ys ∧ ys.take used.toNat = out ∧
    ∀ j, i ≤ j → ys[j]? = xs[j]?

namespace Progress
variable {s : Slice} {h heap : Heap} {xs out : List UInt32} {i : Nat} {used : UInt32}

theorem start (input : s.Models h xs) : Progress s h xs 0 [] 0 h :=
  ⟨rfl, Nat.zero_le _, .refl _ _, rfl, xs, input, rfl, fun _ _ => rfl⟩

theorem read (ok : Progress s h xs i out used heap) (hi : i < xs.length) :
    s.load (UInt32.ofNat i) heap = .ok (xs[i].toBitVec, heap) := by
  obtain ⟨ys, rep, _, suffix⟩ := ok.contents
  have eq := suffix i (Nat.le_refl _)
  rw [List.getElem?_eq_getElem hi] at eq
  obtain ⟨bound, val⟩ := List.getElem?_eq_some_iff.mp eq
  rw [rep.loadAt i bound, val]

theorem skip (ok : Progress s h xs i out used heap) :
    Progress s h xs (i+1) out used heap := by
  obtain ⟨ys, rep, pre, suffix⟩ := ok.contents
  exact ⟨ok.count, Nat.le_succ_of_le ok.behind, ok.frame, ok.owner, ys, rep, pre,
    fun j hj => suffix j (Nat.le_of_succ_le hj)⟩

theorem emit (ok : Progress s h xs i out used heap) (hi : i < s.size.toNat) (y : UInt32) :
    ∃ after, s.store used y heap = .ok ((), after) ∧
      Progress s h xs (i+1) (out ++ [y]) (used+1) after := by
  obtain ⟨ys, rep, pre, suffix⟩ := ok.contents
  have lt := Nat.lt_of_le_of_lt ok.behind hi
  have room : used.toNat < ys.length := by rwa [← rep.size_eq]
  have next : (used + 1).toNat = used.toNat + 1 := by
    have := s.size.toNat_lt
    rw [UInt32.toNat_add, UInt32.toNat_one, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨after, store, updated, size, owner, other⟩ := rep.store used y room
  refine ⟨after, store, ?_, ?_, ok.frame.trans ⟨size, other⟩, owner.trans ok.owner,
    _, updated, ?_, ?_⟩
  · simp [next, ok.count]
  · rw [next]; exact Nat.succ_le_succ ok.behind
  · have idx : used.toNat < (ys.set used.toNat y).length := by simpa using room
    rw [next, List.take_succ_eq_append_getElem idx, List.take_set_of_le (Nat.le_refl _),
      List.getElem_set_self idx, pre]
  · intro j hj
    have ne := Nat.ne_of_lt (Nat.lt_of_le_of_lt ok.behind hj)
    rw [List.getElem?_set, ite_eq_right ne, suffix j (Nat.le_of_succ_le hj)]

theorem output (input : s.Models h xs)
    (done : Progress s h xs xs.length out used heap) :
    used.toNat ≤ s.size.toNat ∧ ∃ ys, s.Models heap ys ∧ ys.take used.toNat = out := by
  obtain ⟨ys, model, prefixEq, _⟩ := done.contents
  exact ⟨by rw [input.size_eq]; exact done.behind, ys, model, prefixEq⟩

end Progress

def spec (f : Step σ) (p : Policy) : Contract (chunk f) p where
  pre := fun ρ h _ => (∃ xs, (ρ .here).Models h xs) ∧
    ∃ state : σ, ρ (.there .here) = Representation.pack state
  post := fun ρ h hist result after events =>
    events = hist ∧ ∀ xs state, (ρ .here).Models h xs →
      ρ (.there .here) = Representation.pack (state : σ) →
      result.1 = Representation.pack (run f state xs).1 ∧
      Progress (ρ .here) h xs xs.length (run f state xs).2 result.2 after
  correct := by
    rintro ρ h hist ⟨⟨xs, input⟩, initial, start⟩
    unfold chunk
    sys_wp
    sys_slice input
    sys_loop (fun i acc heap events =>
      events = hist ∧ acc.1 = Representation.pack (run f initial (xs.take i)).1 ∧
      Progress (ρ .here) h xs i (run f initial (xs.take i)).2 acc.2 heap)
    · exact ⟨rfl, start, Progress.start input⟩
    · rintro i hi acc heap _ ⟨rfl, state, progress⟩
      have idx : i < xs.length := by rwa [← input.size_eq]
      sys_wp
      refine ⟨_, _, progress.read idx, ?_⟩
      apply (f.spec ((run f initial (xs.take i)).1, xs[i]) p).use
      · simp only [Args.eval, Env.push, state]; rfl
      rintro _ _ _ ⟨rfl, rfl, rfl⟩
      rw [List.take_succ_eq_append_getElem idx, run_append]
      have single (a : σ × List UInt32) (x : UInt32) :
          resume f a [x] = ((f.model (a.1, x)).1, a.2 ++ (f.model (a.1, x)).2.toList) := rfl
      rw [single]
      generalize f.model ((run f initial (xs.take i)).1, xs[i]) = result
      simp only [Program.matchOption, Program.wp, Expr.eval, Env.push]
      rcases result with ⟨next, _ | y⟩
      · exact Or.inl ⟨rfl, trivial, rfl, by simpa using progress.skip⟩
      · obtain ⟨after, store, written⟩ := progress.emit hi y
        exact Or.inr ⟨rfl, after, store, trivial, rfl, written⟩
    · rintro _ _ _ ⟨rfl, state, done⟩
      refine ⟨rfl, ?_⟩
      intro ys other valid eq
      cases input.unique valid
      cases (inferInstance : Representation σ).injective (start.symm.trans eq)
      rw [input.size_eq, List.take_length] at state done
      exact ⟨state, done⟩

end
end Sys.Stream
