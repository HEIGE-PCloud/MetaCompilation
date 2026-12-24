module

public import Sys.Safety

/-! A total evaluator for finite source programs, justified against observations
of their denotation. This lets the backend use structural simulation without a
fuel assumption or a source-level termination obligation for straight-line code. -/
open MetaCompilation.Runtime

namespace Sys
@[expose] public section

abbrev Result (α : Type) := History × Except Fault (α × Heap)

def Result.bind (r : Result α) (k : α → Heap → History → Result β) : Result β :=
  match r with
  | (hist, .error f) => (hist, .error f)
  | (hist, .ok (a, h)) => k a h hist

def evalFold (body : Nat → α → Heap → History → Result α) :
    Nat → Nat → α → Heap → History → Result α
  | 0, _, x, h, hist => (hist, .ok (x, h))
  | n + 1, i, x, h, hist => Result.bind (body i x h hist) (evalFold body n (i + 1))

/-- A syntactic witness that a stopped body can only return its incoming
state. The evaluator, loan analysis and compiler share this one test. -/
inductive LoopGuard : {a : Ty} → Program (.u32 :: a :: Γ) a δ → Type where
  | never {a : Ty} {body : Program (.u32 :: a :: Γ) a δ} : LoopGuard body
  | first {b : Ty} {rest : Program (.u32 :: .prod .bool b :: Γ) (.prod .bool b) δ} :
    LoopGuard (.branch (.fst (.var (.there .here))) (.ret (.var (.there .here))) rest)

def Program.loopGuard : {a : Ty} → (body : Program (.u32 :: a :: Γ) a δ) → LoopGuard body
  | .prod .bool _, .branch (.fst (.var (.there .here))) (.ret (.var (.there .here))) _ => .first
  | _, _ => .never

def LoopGuard.test {a : Ty} {body : Program (.u32 :: a :: Γ) a δ} :
    LoopGuard body → Value a → Bool
  | .never, _ => false
  | .first, x => x.1

def evalUntil (stop : α → Bool) (body : Nat → α → Heap → History → Result α) :
    Nat → Nat → α → Heap → History → Result α
  | 0, _, x, h, hist => (hist, .ok (x, h))
  | n + 1, i, x, h, hist =>
    if stop x then (hist, .ok (x, h))
    else Result.bind (body i x h hist) (evalUntil stop body n (i + 1))

abbrev RecRun (Γ : List Ty) (a : Ty) := Env Γ → Heap → History → Result (Value a)
abbrev RecEval := RecSlot RecRun

def recursiveEval (step : RecRun Γ a → RecRun Γ a) :=
  descend (fun _ _ hist => (hist, .error .assertionFailed)) step

def Program.eval {p : Policy} (handler : p.Handler) (ρ : Env Γ) (h : Heap) (hist : History)
    (code : Program Γ t δ) (self : RecEval δ := by exact ()) : Result (Value t) :=
  match code with
  | .ret x => (hist, .ok (x.eval ρ, h))
  | .bind a b => Result.bind (a.eval handler ρ h hist self) fun x h' hist' =>
    b.eval handler (Env.push ρ x) h' hist' self
  | .call callee args => callee.eval handler (args.eval ρ) h hist
  | .selfCall args => self (args.eval ρ) h hist
  | .recursive depth body args =>
    recursiveEval (fun call env heap events => body.eval handler env heap events call)
      depth (args.eval ρ) h hist
  | .fold count init body =>
    evalUntil body.loopGuard.test (fun i x h' hist' => body.eval handler (Env.iter ρ i x) h' hist' self)
      (count.eval ρ).toNat 0 (init.eval ρ) h hist
  | .switch tag left right =>
    if tag.eval ρ = 0 then left.eval handler ρ h hist self else
    if tag.eval ρ = 1 then right.eval handler ρ h hist self else (hist, .error .invalidTag)
  | .branch test yes no =>
    if test.eval ρ then yes.eval handler ρ h hist self else no.eval handler ρ h hist self
  | .length s => (hist, (s.eval ρ).length h)
  | .get s i => Result.bind (hist, (s.eval ρ).load (i.eval ρ) h) fun x h' hist' =>
    (hist', .ok (UInt32.ofBitVec x, h'))
  | .set s i x => (hist, (s.eval ρ).store (i.eval ρ) (x.eval ρ) h)
  | .borrow _ s i n => (hist, (s.eval ρ).full.sub (i.eval ρ) (n.eval ρ) h)
  | .reborrow _ w i n => (hist, (w.eval ρ).sub (i.eval ρ) (n.eval ρ) h)
  | .width w => (hist, (w.eval ρ).width h)
  | .peek w i => Result.bind (hist, (w.eval ρ).load (i.eval ρ) h) fun x h' hist' =>
    (hist', .ok (UInt32.ofBitVec x, h'))
  | .poke w i x => (hist, (w.eval ρ).store (i.eval ρ) (x.eval ρ) h)
  | .alloc =>
    let r := (handler hist (.allocate 1)).val
    (⟨.allocate 1, r⟩ :: hist, if r then
      .ok (⟨⟨h.size⟩⟩, h.push (some ⟨1, true, fun _ => none⟩))
      else .error .allocationFailed)
  | .attempt n yes no =>
    let count := n.eval ρ
    let r := (handler hist (.allocate count)).val
    let events := ⟨.allocate count, r⟩ :: hist
    if r then
      yes.eval handler (Env.push (t := .slice) ρ ⟨⟨h.size⟩, count⟩)
        (h.push (some ⟨count, true, fun _ => none⟩)) events self
    else no.eval handler ρ h events self
  | .allocSlice n =>
    let count := n.eval ρ
    let r := (handler hist (.allocate count)).val
    (⟨.allocate count, r⟩ :: hist, if r then
      .ok (⟨⟨h.size⟩, count⟩, h.push (some ⟨count, true, fun _ => none⟩))
      else .error .allocationFailed)
  | .release s => (hist, Heap.dealloc (s.eval ρ).size (s.eval ρ).base h)
  | .rmw kind s i x => (hist, (s.eval ρ).rmw kind (i.eval ρ) (x.eval ρ) h)
  | .dot4 args => (hist, Sys.dot4 (args.eval ρ) h)
  | .foreign decl x y =>
    let a := x.eval ρ
    let b := y.eval ρ
    let req := Request.foreign decl.symbol a b
    let reply := (handler hist req).val
    (⟨req, reply⟩ :: hist, if decl.model a b = some reply then .ok (reply, h)
      else .error .foreignContract)
  | .check expected test =>
    (hist, if test.eval ρ = expected then .ok ((), h) else .error .assertionFailed)
  | .intDiv (k := k) rem x y => (hist, if y.eval ρ = 0 then .error .divisionByZero
    else if k.divOverflow (x.eval ρ) (y.eval ρ) then .error .poison
    else .ok (k.divResult rem (x.eval ρ) (y.eval ρ), h))
  | .checkedRem x y => (hist, if y.eval ρ = 0 then .error .divisionByZero
    else .ok (x.eval ρ % y.eval ρ, h))
  | .checkedDiv x y => (hist, if y.eval ρ = 0 then .error .divisionByZero
    else .ok (x.eval ρ / y.eval ρ, h))

theorem LoopGuard.inert {a : Ty} {body : Program (.u32 :: a :: Γ) a δ}
    (guard : LoopGuard body) (x : Value a) (stopped : guard.test x = true)
    {p : Policy} (handler : p.Handler) (ρ : Env Γ) (i : Nat) (h : Heap) (hist : History) (self : RecEval δ) :
    body.eval handler (Env.iter ρ i x) h hist self = (hist, .ok (x, h)) := by
  cases guard with
  | never => contradiction
  | first =>
    simp [test] at stopped
    simp [Program.eval, Expr.eval, Env.iter, Env.push, stopped]

theorem evalUntil_eq {stop : α → Bool} {step : Nat → α → Heap → History → Result α}
    (inert : ∀ x, stop x = true → ∀ i h hist, step i x h hist = (hist, .ok (x,h)))
    (n i : Nat) (x : α) (h : Heap) (hist : History) :
    evalUntil stop step n i x h hist = evalFold step n i x h hist := by
  induction n generalizing i x h hist with
  | zero => rfl
  | succ n ih =>
    rw [evalUntil, evalFold]
    split
    · rename_i done
      rw [inert x done, Result.bind, ← ih]
      cases n <;> simp [evalUntil, done]
    · exact congrArg (Result.bind _) (funext fun y => funext fun heap => funext fun log => ih _ y heap log)

/-- The budget spent before reaching the continuation is independent of it.
A fault short-circuits the continuation and preserves the request history. -/
def Finishes {p : Policy} (handler : p.Handler) (x : Sys α) (h : Heap) (hist : History)
    (out : Result α) : Prop :=
  ∃ cost : Nat, ∀ {β : Type} (k : α → Sys β) (n : Nat),
    ((x >>= k).observe (n + cost + 1) h).run handler hist =
    match out with
    | (hist', .error f) => (hist', some (.error f))
    | (hist', .ok (a, h')) => ((k a).observe (n + 1) h').run handler hist'

namespace Finishes
variable {p : Policy} {handler : p.Handler}

theorem pure (a : α) : Finishes handler (Pure.pure a) h hist (hist, .ok (a, h)) :=
  ⟨0, fun _ _ => rfl⟩

theorem atomic (f : Exec α) : Finishes handler (Sys.atomic f) h hist (hist, f h) := by
  refine ⟨0, fun {β} k n => ?_⟩
  change (((Sys.atomic f).observe (n + 1) h).bind k).run handler hist = _
  cases e : f h <;> simp [Sys.atomic, e, Trace.bind, Trace.run]

theorem request {q : Request} {k : q.Reply → Sys α}
    (next : Finishes handler (k (handler hist q).val) h (⟨q, (handler hist q).val⟩ :: hist) r) :
    Finishes handler (ask q >>= k) h hist r := by
  obtain ⟨cost, done⟩ := next
  refine ⟨cost + 1, fun {β} cont n => ?_⟩
  rw [bind_assoc]
  exact done cont n

theorem bind {x : Sys α} {k : α → Sys β} {r : Result α} {g : α → Heap → History → Result β}
    (first : Finishes handler x h hist r)
    (next : ∀ a h' hist', r = (hist', .ok (a, h')) → Finishes handler (k a) h' hist' (g a h' hist')) :
    Finishes handler (x >>= k) h hist (Result.bind r g) := by
  obtain ⟨cost, done⟩ := first
  rcases r with ⟨hist', f | ⟨a,h'⟩⟩
  · refine ⟨cost, fun {γ} rest n => ?_⟩
    rw [bind_assoc]
    exact done _ n
  · obtain ⟨more, finish⟩ := next a h' hist' rfl
    refine ⟨more + cost, fun {γ} rest n => ?_⟩
    rw [bind_assoc, ← Nat.add_assoc n more cost, done]
    exact finish rest n

theorem fold {body : Nat → α → Sys α} {run : Nat → α → Heap → History → Result α}
    (step : ∀ i x h hist, Finishes handler (body i x) h hist (run i x h hist))
    (n i : Nat) (x : α) (h : Heap) (hist : History) :
    Finishes handler (foldFrom body n i x) h hist (evalFold run n i x h hist) := by
  induction n generalizing i x h hist with
  | zero => exact Finishes.pure x
  | succ n ih =>
    rw [foldFrom, evalFold]
    exact (step i x h hist).bind fun _ _ _ _ => ih _ _ _ _

theorem run {x : Sys α} {out : Result α} (fin : Finishes handler x h [] out) :
    ∃ n, x.run handler n h = (out.1, some out.2) := by
  obtain ⟨cost, done⟩ := fin
  specialize done (Pure.pure : α → Sys α) 0
  rw [bind_pure] at done
  refine ⟨0 + cost + 1, ?_⟩
  rcases out with ⟨hist, f | ⟨a,h'⟩⟩ <;> exact done

end Finishes

theorem Program.finishesWith (code : Program Γ t δ) {p : Policy} (handler : p.Handler)
    {semantic : RecMeaning δ} {exec : RecEval δ}
    (agrees : RecRel (F := fun Γ a => Env Γ → Sys (Value a)) (G := RecRun)
      (fun _ _ f g => ∀ ρ h hist, Finishes handler (f ρ) h hist (g ρ h hist)) (δ := δ) semantic exec)
    (ρ : Env Γ) (h : Heap) (hist : History) :
    Finishes handler (code.denote ρ semantic) h hist (code.eval handler ρ h hist exec) := by
  induction code generalizing h hist with
  | ret => exact Finishes.pure _
  | bind a b ia ib =>
    rw [denote, eval]
    exact (ia agrees ρ h hist).bind fun _ _ _ _ => ib agrees _ _ _
  | call callee args ih => exact ih (semantic := ()) (exec := ()) trivial (args.eval ρ) h hist
  | selfCall args => exact agrees _ _ _
  | recursive depth body args ih =>
    rw [denote, eval]
    suffices ∀ ρ h hist, Finishes handler
        (recursiveMeaning (fun call env => body.denote env call) depth ρ) h hist
        (recursiveEval (fun call env heap events => body.eval handler env heap events call)
          depth ρ h hist) from this _ _ _
    induction depth with
    | zero => exact fun _ _ _ => Finishes.atomic (fun _ => .error .assertionFailed)
    | succ n hyp =>
      intro env heap events
      simp only [recursiveMeaning, recursiveEval, descend]
      apply ih
      exact hyp
  | fold count init body ih =>
    rw [denote, eval]
    rw [evalUntil_eq (fun x stop i heap events => body.loopGuard.inert x stop handler ρ i heap events exec)]
    exact Finishes.fold (fun i x => ih agrees (Env.iter ρ i x)) _ _ _ _ _
  | switch tag l r il ir =>
    rw [denote, eval]
    split
    · exact il agrees _ _ _
    split
    · exact ir agrees _ _ _
    · exact Finishes.atomic _
  | branch test yes no iy ino =>
    rw [denote, eval]
    split
    · exact iy agrees _ _ _
    · exact ino agrees _ _ _
  | rmw | dot4 | length | width | borrow | reborrow | poke => exact Finishes.atomic _
  | get | peek =>
    rw [denote, eval]
    exact (Finishes.atomic _).bind fun _ _ _ _ => Finishes.pure _
  | set s i x => exact Finishes.atomic _
  | release s => exact Finishes.atomic _
  | foreign decl x y =>
    refine ⟨1, fun {β} k n => ?_⟩
    rw [denote, Foreign.invoke, bind_assoc, eval]
    let reply := (handler hist (.foreign decl.symbol (x.eval ρ) (y.eval ρ))).val
    change (((if decl.model (x.eval ρ) (y.eval ρ) = some reply then _ else _) >>= k).observe
      (n + 1) h).run handler _ = _
    split <;> rfl
  | check expected test =>
    rw [denote, eval, Sys.check]
    split
    · exact Finishes.pure _
    · exact Finishes.atomic _
  | intDiv rem x y =>
    rw [denote, eval, checkedIntDiv]
    split
    · exact Finishes.atomic _
    split
    · exact Finishes.atomic _
    · exact Finishes.pure _
  | checkedRem x y =>
    rw [denote, eval, Sys.checkedRem]
    split
    · exact Finishes.atomic _
    · exact Finishes.pure _
  | checkedDiv x y =>
    rw [denote, eval, Sys.checkedDiv]
    split
    · exact Finishes.atomic _
    · exact Finishes.pure _
  | alloc =>
    refine ⟨1, fun {β} k n => ?_⟩
    rw [denote, Cell.alloc, bind_assoc, eval]
    change (((if (handler hist (.allocate 1)).val then _ else _) >>= k).observe
      (n + 1) h).run handler _ = _
    cases e : (handler hist (.allocate 1)).val <;> rfl

  | attempt count yes no iy ino =>
    rw [denote, eval]
    apply Finishes.request
    split
    · exact (Finishes.atomic _).bind (g := fun base h' hist' =>
        yes.eval handler (Env.push (t := .slice) ρ ⟨base, count.eval ρ⟩) h' hist' exec) (fun _ _ _ _ => iy agrees _ _ _)
    · exact ino agrees _ _ _
  | allocSlice count =>
    refine ⟨1, fun {β} k n => ?_⟩
    rw [denote, Slice.alloc, bind_assoc, eval]
    change (((if (handler hist (.allocate (count.eval ρ))).val then _ else _) >>= k).observe
      (n + 1) h).run handler _ = _
    cases e : (handler hist (.allocate (count.eval ρ))).val <;> rfl


theorem Program.finishes (code : Program Γ t) {p : Policy} (handler : p.Handler)
    (ρ : Env Γ) (h : Heap) (hist : History) :
    Finishes handler (code.denote ρ) h hist (code.eval handler ρ h hist) :=
  code.finishesWith handler (semantic := ()) (exec := ()) trivial ρ h hist

theorem Certified.eval_correct (src : Certified Γ t p P Q) (handler : p.Handler)
    (ρ : Env Γ) (h : Heap) (pre : P ρ h) :
    ∃ x h' hist n, src.program.eval handler ρ h [] = (hist, .ok (x, h')) ∧
      (src.program.denote ρ).run handler n h = (hist, some (.ok (x, h'))) ∧ Q ρ h x h' hist := by
  have triple := src.correct ρ h pre
  obtain ⟨n, done⟩ := (src.program.finishes handler ρ h []).run
  cases e : src.program.eval handler ρ h [] with
  | mk hist r =>
    rw [e] at done
    rcases r with f | ⟨x,h'⟩
    · exact False.elim (triple.safe handler n f (congrArg Prod.snd done))
    · exact ⟨x, h', hist, n, rfl, done, triple.post handler done⟩

end
end Sys
