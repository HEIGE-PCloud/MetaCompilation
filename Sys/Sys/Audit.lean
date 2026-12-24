module
public import Sys.Complete
public import Sys.Lifetime

/-! Path-sensitive loan inference over typed source programs. Memory
events are proof data. They are absent from both the runtime ABI and
the generated code. -/
open MetaCompilation.Runtime

namespace Sys
@[expose] public section
namespace Loan

/-- Products retain separate loan paths. Projecting a field must not
authorize access through a sibling's loan. -/
inductive Origin where
  | leaf (path : Path)
  | pair (left right : Origin)
  deriving Repr

def Origin.paths : Origin → Path
  | .leaf path => path
  | .pair left right => left.paths ++ right.paths

def Origin.fst : Origin → Origin
  | .pair x _ => x
  | .leaf p => .leaf p

def Origin.snd : Origin → Origin
  | .pair _ y => y
  | .leaf p => .leaf p

/-- Store events newest first. A path is copied on assignment and passed
through calls, returns, loop accumulators and branch results. -/
structure State where
  origin : Origin
  log : List Event
  deriving Repr

def State.lend (log : List Event) (parent : Path) (w : Window) (writable : Bool) : State :=
  ⟨.leaf (log.length :: parent), ⟨parent, .lend (.ofWindow w writable)⟩ :: log⟩

def State.access (log : List Event) (via : Path) (w : Window) (i : UInt32) (write : Bool) : State :=
  ⟨.leaf [], ⟨via, .access ⟨w.source.base, w.start + i.toNat, 1, write⟩⟩ :: log⟩

abbrev Names (Γ : List Ty) := ∀ {t : Ty}, Var Γ t → Origin

def Names.push (names : Names Γ) (path : Origin) : Names (t :: Γ)
  | _, .here => path
  | _, .there i => names i

def Names.args (names : Names Γ) : Args Γ I → Names I
  | .nil => fun i => nomatch i
  | .cons v rest => Names.push (names.args rest) (names v)

def Names.expr (names : Names Γ) : Expr Γ t → Origin
  | .var v => names v
  | .pair x y => .pair (names.expr x) (names.expr y)
  | .fst p => (names.expr p).fst
  | .snd p => (names.expr p).snd
  | _ => .leaf []

def input (log : List Event) : (t : Ty) → Value t → State
  | .window m, w => State.lend log [] w m
  | .prod a b, (x, y) =>
    let l := input log a x
    let r := input l.log b y
    ⟨.pair l.origin r.origin, r.log⟩
  | _, _ => ⟨.leaf [], log⟩

def initial : (Γ : List Ty) → Env Γ → Names Γ × List Event
  | [], _ => ⟨(fun i => nomatch i), []⟩
  | t :: Γ, ρ =>
    let (names, log) := initial Γ (fun v => ρ (.there v))
    let arg := input log t (ρ .here)
    (Names.push names arg.origin, arg.log)

/-- Only returning a reference to the external caller forces a use at
the exit. A local function's returned path flows into its continuation. -/
def State.events (st : State) : List Event :=
  st.log.reverse ++ [⟨st.origin.paths, .touch⟩]

def State.Valid (st : State) : Prop := ValidFrom 0 st.events

def erase (r : Result (α × State)) : Result α :=
  Result.bind r fun pair h hist => (hist, .ok (pair.1, h))

def attach (r : Result α) (f : α → State) : Result (α × State) :=
  Result.bind r fun a h hist => (hist, .ok ((a, f a), h))

theorem erase_attach (r : Result α) (f : α → State) : erase (attach r f) = r := by
  rcases r with ⟨hist, fault | ⟨x, h⟩⟩ <;> rfl

theorem erase_bind {r : Result (α × State)}
    {f : α × State → Heap → History → Result (β × State)}
    {g : α → Heap → History → Result β}
    (next : ∀ pair h hist, erase (f pair h hist) = g pair.1 h hist) :
    erase (Result.bind r f) = Result.bind (erase r) g := by
  rcases r with ⟨hist, fault | ⟨pair, h⟩⟩
  · rfl
  · exact next pair h hist

theorem erase_fold {stop : α → Bool} {f : Nat → α × State → Heap → History → Result (α × State)}
    {g : Nat → α → Heap → History → Result α}
    (step : ∀ i pair h hist, erase (f i pair h hist) = g i pair.1 h hist)
    (n i : Nat) (pair : α × State) (h : Heap) (hist : History) :
    erase (evalUntil (fun x => stop x.1) f n i pair h hist) = evalUntil stop g n i pair.1 h hist := by
  induction n generalizing i pair h hist with
  | zero => rfl
  | succ n ih =>
    rw [evalUntil, evalUntil]
    split
    · rfl
    · rw [erase_bind (ih (i + 1)), step]

end Loan
open Loan

/-- Primitive effects are computed using evaluated operands, so aliases
of the same underlying allocation are checked against each other. -/
def Program.effect (ρ : Env Γ) (names : Names Γ) (log : List Loan.Event) :
    Program Γ t δ → Value t → State
  | .ret e, _ => ⟨names.expr e, log⟩
  | .borrow m _ _ _, w => State.lend log [] w m
  | @Program.reborrow _ m _ shared parent _ _, w =>
    State.lend log (names.expr parent).paths w (if shared then false else m)
  | .dot4 args, _ =>
    let values : Env DotArgs := args.eval ρ
    let a := values .here
    let i := values (.there .here)
    let b := values (.there (.there .here))
    let j := values (.there (.there (.there .here)))
    ⟨.leaf [], ⟨[], .access ⟨b.base, j.toNat, 4, false⟩⟩ ::
      ⟨[], .access ⟨a.base, i.toNat, 4, false⟩⟩ :: log⟩
  | .get s i, _ => State.access log [] (s.eval ρ).full (i.eval ρ) false
  | .rmw _ s i _, _ => State.access log [] (s.eval ρ).full (i.eval ρ) true
  | .set s i _, _ => State.access log [] (s.eval ρ).full (i.eval ρ) true
  | .peek w i, _ => State.access log (names.expr w).paths (w.eval ρ) (i.eval ρ) false
  | .poke w i _, _ => State.access log (names.expr w).paths (w.eval ρ) (i.eval ρ) true
  | .width w, _ => ⟨.leaf [], ⟨(names.expr w).paths, .touch⟩ :: log⟩
  | .release s, _ => ⟨.leaf [], ⟨[], .release (s.eval ρ).base⟩ :: log⟩
  | _, _ => ⟨.leaf [], log⟩

abbrev RecLog (Γ : List Ty) (t : Ty) :=
  Env Γ → Names Γ → Heap → History → List Loan.Event → Result (Value t × State)

def recursiveAudit (step : RecLog Γ t → RecLog Γ t) :=
  descend (fun _ _ _ hist _ => (hist, .error .assertionFailed)) step

-- Only used for primitive leaves. Calls are audited explicitly below.
def noCalls : (δ : RecScope) → RecEval δ
  | none => ()
  | some _ => fun _ _ hist => (hist, .error .assertionFailed)

def Program.audit {p : Policy} (handler : p.Handler) (ρ : Env Γ) (names : Names Γ)
    (h : Heap) (hist : History) (log : List Loan.Event)
    (code : Program Γ t δ) (self : RecSlot RecLog δ := by exact ()) : Result (Value t × State) :=
  match code with
  | .bind a b =>
    Result.bind (a.audit handler ρ names h hist log self) fun (x, st) mid events =>
      b.audit handler (Env.push ρ x) (Names.push names st.origin) mid events st.log self
  | .call callee args => callee.audit handler (args.eval ρ) (names.args args) h hist log
  | .selfCall args => self (args.eval ρ) (names.args args) h hist log
  | .recursive depth body args =>
    recursiveAudit (fun call env ns heap events trace =>
      body.audit handler env ns heap events trace call) depth (args.eval ρ) (names.args args) h hist log
  | .switch tag left right =>
    if tag.eval ρ = 0 then left.audit handler ρ names h hist log self else
    if tag.eval ρ = 1 then right.audit handler ρ names h hist log self else (hist, .error .invalidTag)
  | .attempt n yes no =>
    let count := n.eval ρ
    let r := (handler hist (.allocate count)).val
    let events := ⟨.allocate count, r⟩ :: hist
    if r then
      yes.audit handler (Env.push (t := .slice) ρ ⟨⟨h.size⟩, count⟩) (Names.push names (.leaf []))
        (h.push (some ⟨count, true, fun _ => none⟩)) events log self
    else no.audit handler ρ names h events log self
  | .branch test yes no => if test.eval ρ then yes.audit handler ρ names h hist log self
    else no.audit handler ρ names h hist log self
  | .fold n init body =>
    evalUntil (fun pair => body.loopGuard.test pair.1) (fun i pair mid events =>
      body.audit handler (Env.iter ρ i pair.1) (Names.push (Names.push names pair.2.origin) (.leaf []))
        mid events pair.2.log self)
      (n.eval ρ).toNat 0 (init.eval ρ, ⟨names.expr init, log⟩) h hist
  | code => attach (code.eval handler ρ h hist (noCalls _)) (code.effect ρ names log)

theorem Program.erase_auditWith (code : Program Γ t δ) {p : Policy} (handler : p.Handler)
    {self : RecSlot RecLog δ} {exec : RecEval δ}
    (agrees : RecRel (F := RecLog) (G := RecRun)
      (fun _ _ f g => ∀ ρ names h hist log, erase (f ρ names h hist log) = g ρ h hist)
      (δ := δ) self exec)
    (ρ : Env Γ) (names : Names Γ) (h : Heap) (hist : History) (log : List Loan.Event) :
    erase (code.audit handler ρ names h hist log self) = code.eval handler ρ h hist exec := by
  induction code generalizing h hist log with
  | bind action body first next =>
    rw [audit, eval, ← first agrees ρ names h hist log]
    apply erase_bind
    exact fun _ _ _ => next agrees _ _ _ _ _
  | call callee args ih => exact ih (self := ()) (exec := ()) trivial _ _ _ _ _
  | selfCall args => exact agrees _ _ _ _ _
  | recursive depth body args ih =>
    suffices ∀ ρ names h hist log,
        erase (recursiveAudit (fun call env ns heap events trace =>
          body.audit handler env ns heap events trace call) depth ρ names h hist log) =
        recursiveEval (fun call env heap events => body.eval handler env heap events call)
          depth ρ h hist from this _ _ _ _ _
    induction depth with
    | zero => exact fun _ _ _ _ _ => rfl
    | succ _ hyp => exact fun _ _ _ _ _ => ih hyp _ _ _ _ _
  | switch tag l r il ir =>
    rw [audit, eval]
    split
    · exact il agrees _ _ _ _ _
    split
    · exact ir agrees _ _ _ _ _
    · rfl
  | branch test yes no left right | attempt test yes no left right =>
    rw [audit, eval]
    split
    · exact left agrees _ _ _ _ _
    · exact right agrees _ _ _ _ _
  | fold count init body ih =>
    rw [audit, eval]
    apply erase_fold
    exact fun _ _ _ _ => ih agrees _ _ _ _ _
  | _ => exact erase_attach _ _

theorem Program.erase_audit (code : Program Γ t) {p : Policy} (handler : p.Handler)
    (ρ : Env Γ) (names : Names Γ) (h : Heap) (hist : History) (log : List Loan.Event) :
    erase (code.audit handler ρ names h hist log) = code.eval handler ρ h hist := by
  exact code.erase_auditWith handler (self := ()) (exec := ()) trivial ρ names h hist log

/-- The trace includes any incoming borrowed arguments, even for empty
windows that still need the allocation to outlive a returned reference. -/
def Program.analyze (code : Program Γ t) {p : Policy} (handler : p.Handler)
    (ρ : Env Γ) (h : Heap) : Result (Value t × State) :=
  let (names, log) := initial Γ ρ
  code.audit handler ρ names h [] log

theorem Program.erase_analyze (code : Program Γ t) {p : Policy} (handler : p.Handler)
    (ρ : Env Γ) (h : Heap) : erase (code.analyze handler ρ h) = code.eval handler ρ h [] :=
  code.erase_audit _ _ _ _ _ _

namespace Loan

def ReturnLive : {a : Ty} → Value a → Heap → Prop
  | .prod a b, x, h => ReturnLive (a := a) x.1 h ∧ ReturnLive (a := b) x.2 h
  | .window _, w, h => ∃ b, Heap.lookup h w.source.base w.source.size = .ok b
  | .slice, s, h => ∃ b, Heap.lookup h s.base s.size = .ok b
  | .cell, c, h => ∃ b, Heap.lookup h c.base 1 = .ok b
  | _, _, _ => True

def Accept (Q : Post (Value t)) : Result (Value t × State) → Prop
  | (_, .error _) => False
  | (hist, .ok ((x, st), h)) => st.Valid ∧ ReturnLive (a := t) x h ∧ Q x h hist

/-- The optional loan checker can be used directly as a source proof.
Quantification over handlers includes all paths under the chosen policy. -/
def Checked (code : Program Γ t) (p : Policy) (P : Env Γ → Heap → Prop)
    (Q : Env Γ → Heap → Post (Value t)) : Prop :=
  ∀ ρ h, P ρ h → ∀ handler : p.Handler, Accept (t := t) (Q ρ h) (code.analyze handler ρ h)

theorem Checked.correct {code : Program Γ t} (ok : Checked code p P Q)
    (pre : P ρ h) : (code.denote ρ).Triple p h [] (Q ρ h) := by
  apply code.triple_of_eval
  intro handler
  have proof := ok _ _ pre handler
  rw [← code.erase_analyze]
  cases e : code.analyze handler ρ h with
  | mk hist result =>
    rw [e] at proof
    rcases result with f | ⟨⟨x, st⟩, after⟩
    · exact False.elim proof
    · exact ⟨x, after, hist, rfl, proof.2.2⟩

def Checked.certify {code : Program Γ t} (ok : Checked code p P Q) : Certified Γ t p P Q :=
  ⟨code, fun _ _ pre => ok.correct pre⟩

end Loan


end
end Sys
