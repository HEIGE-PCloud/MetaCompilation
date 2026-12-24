module
public import Sys.Stream

/-! A bounded streaming file transfer. The host may split a read or write,
or report failure at any point. A zero-length write with data pending fails.
A successful open creates one obligation to close, including on errors. -/

namespace Sys.File
@[expose] public section

abbrev Bytes := List UInt8

private theorem append_prefix {xs ys : Bytes} (zs : Bytes) (h : xs <+: ys) :
    zs ++ xs <+: zs ++ ys := by
  obtain ⟨tail, rfl⟩ := h
  exact ⟨tail, List.append_assoc ..⟩

/-- The host acknowledges a positive prefix, reports an error, or stalls.
The last two outcomes have the same failure result. -/
inductive Drain : Bytes → Bytes → Bool → Prop where
  | done : Drain [] [] true
  | failed : Drain (x :: xs) [] false
  | sent (n : Nat) (progress : 0 < n) (fits : n ≤ pending.length)
      (rest : Drain (pending.drop n) written success) :
      Drain pending (pending.take n ++ written) success

theorem Drain.correct (d : Drain pending written success) :
    written <+: pending ∧ (success → written = pending) := by
  induction d with
  | done => exact ⟨List.prefix_refl _, fun _ => rfl⟩
  | failed => exact ⟨⟨_, rfl⟩, by simp⟩
  | @sent written success pending n _ _ _ ih =>
    constructor
    · simpa using append_prefix (pending.take n) ih.1
    · intro ok
      rw [ih.2 ok, List.take_append_drop]

variable {σ : Type} [Representation σ]

def transform (f : Stream.Step σ) (state : σ) (input : Bytes) : σ × Bytes :=
  let (next, out) := Stream.run f state (input.map UInt8.toUInt32)
  (next, out.map UInt32.toUInt8)

theorem transform_append (f : Stream.Step σ) (state : σ) (xs ys : Bytes) :
    transform f state (xs ++ ys) =
      let a := transform f state xs
      let b := transform f a.1 ys
      (b.1, a.2 ++ b.2) := by
  simp [transform, Stream.run_append, Stream.resume]

/-- A user-supplied invariant over a consumed byte prefix, current state and
all complete output so far. The step sees just one more input byte. -/
theorem invariant (f : Stream.Step σ) (initial : σ)
    (P : Bytes → σ → Bytes → Prop)
    (start : P [] initial [])
    (step : ∀ xs state output x, P xs state output →
      let next := transform f state [x]
      P (xs ++ [x]) next.1 (output ++ next.2)) (input : Bytes) :
    P input (transform f initial input).1 (transform f initial input).2 := by
  induction input using Stream.snoc_induction with
  | nil => exact start
  | snoc xs x ih =>
    rw [transform_append]
    exact step xs _ _ x ih

def capacity : Nat := 4096

/-- A finite file snapshot and actual bytes acknowledged by the host.
Only a completed drain allows the next read. -/
inductive Transfer (f : Stream.Step σ) : σ → Bytes → Bytes → Bool → Prop where
  | eof : Transfer f state [] [] true
  | readError : Transfer f state input [] false
  | writeError (nonempty : chunk ≠ []) (small : chunk.length ≤ capacity)
      (error : Drain (transform f state chunk).2 written false) :
      Transfer f state (chunk ++ unread) written false
  | next (nonempty : chunk ≠ []) (small : chunk.length ≤ capacity)
      (ok : Drain (transform f state chunk).2 written true)
      (rest : Transfer f (transform f state chunk).1 unread output success) :
      Transfer f state (chunk ++ unread) (written ++ output) success

theorem Transfer.correct {f : Stream.Step σ} (t : Transfer f state input output success) :
    output <+: (transform f state input).2 ∧ (success → output = (transform f state input).2) := by
  induction t with
  | eof => exact ⟨List.prefix_refl _, fun _ => rfl⟩
  | readError => exact ⟨⟨_, rfl⟩, by simp⟩
  | writeError _ _ error =>
    rw [transform_append]
    exact ⟨error.correct.1.trans (List.prefix_append ..), by simp⟩
  | next _ _ ok _ ih =>
    rw [transform_append, ok.correct.2 rfl]
    exact ⟨append_prefix _ ih.1, fun h => congrArg (_ ++ ·) (ih.2 h)⟩

theorem Drain.complete (xs : Bytes) : Drain xs xs true := by
  cases xs with
  | nil => exact .done
  | cons x xs =>
    let data := x :: xs
    have empty : Drain (data.drop data.length) [] true := by
      rw [List.drop_length]
      exact .done
    simpa [data] using Drain.sent data.length (by simp [data]) (Nat.le_refl _) empty

/-- Every finite input has a successful run, even if the host delivers a
single byte per read. This does not assume that actual I/O cannot fail. -/
theorem Transfer.complete (f : Stream.Step σ) (state : σ) (input : Bytes) :
    Transfer f state input (transform f state input).2 true := by
  induction input generalizing state with
  | nil => exact .eof
  | cons x xs ih =>
    rw [show x :: xs = [x] ++ xs from rfl, transform_append]
    exact .next (by simp) (by simp [capacity]) (Drain.complete _) (ih _)

/-- Only successfully opened streams are live. An attempted fclose consumes
its stream even if flushing or closing it returns an error. -/
inductive Handle where
  | input | output
  deriving DecidableEq, Repr

inductive Event where
  | openFile (which : Handle) (ok : Bool)
  | transfer (ok : Bool)
  | closeFile (which : Handle) (ok : Bool)
  deriving DecidableEq, Repr

/-- Validate the open/transfer/close protocol independently of the status
code. Reads and writes require both handles, in their respective roles. -/
def replay : List Handle → List Event → Option (List Handle)
  | live, [] => some live
  | live, .openFile which ok :: rest =>
    if which ∈ live then none else replay (if ok then which :: live else live) rest
  | live, .transfer _ :: rest =>
    if live = [.output, .input] then replay live rest else none
  | live, .closeFile which _ :: rest =>
    if live.head? = some which then replay live.tail rest else none

inductive Session where
  | inputError
  | outputError (closeInput : Bool)
  | opened (transfer closeOutput closeInput : Bool)
  deriving DecidableEq

def Session.events : Session → List Event
  | .inputError => [.openFile .input false]
  | .outputError closed => [.openFile .input true, .openFile .output false, .closeFile .input closed]
  | .opened sent outOk inOk =>
    [.openFile .input true, .openFile .output true, .transfer sent,
     .closeFile .output outOk, .closeFile .input inOk]

def Session.ok : Session → Bool
  | .opened sent outOk inOk => sent && outOk && inOk
  | _ => false

theorem Session.balanced (r : Session) : replay [] r.events = some [] := by
  cases r <;> rfl

theorem Session.success (r : Session) : r.ok = true ↔ r = .opened true true true := by
  cases r <;> simp [ok, and_assoc]

/-- Only transfer success followed by two successful closes counts as a
successful file command. On failure the acknowledged bytes form a prefix.
This makes no claim about durable storage after a device or close error. -/
theorem Transfer.session {f : Stream.Step σ} (t : Transfer f state input output success)
    (outOk inOk : Bool) :
    let r := Session.opened success outOk inOk
    replay [] r.events = some [] ∧ output <+: (transform f state input).2 ∧
    (r.ok → output = (transform f state input).2) := by
  refine ⟨Session.balanced _, t.correct.1, fun h => t.correct.2 ?_⟩
  simp [Session.ok] at h
  exact h.1.1

/-- Malformed input has a distinct exit status only after the transfer
and both closes succeed. I/O failure takes priority. -/
def Session.status (r : Session) (accepted : Bool) : UInt32 :=
  if r.ok then if accepted then 0 else 3 else 1

theorem Session.status_zero (r : Session) (accepted : Bool) :
    r.status accepted = 0 ↔ r.ok ∧ accepted := by
  unfold status
  cases r.ok <;> cases accepted <;> decide

def finishSpec (finish : PureFn σ Bool) :=
  Contract.snapshots (fun state => finish.spec state MetaCompilation.Runtime.Policy.unrestricted)

end
end Sys.File
