module
import MLIR.Sys.Span
meta import MLIR.Sys.Span

namespace MLIR.Sys.DataTests

inductive Message where
  | empty
  | word (x : UInt32)
  | pair (x y : UInt32)
  deriving Representation

def readMessage := sys% (m : Message, fallback : UInt32) do
  match m with
  | Message.pair x y => return x * 10 + y
  | Message.empty => return fallback
  | Message.word x => return x

example (m : Message) (n : UInt32) :
    readMessage.denote (Env.push (Env.push Env.empty n) (Representation.pack m)) =
      pure (match m with
        | .empty => n
        | .word x => x
        | .pair x y => x * 10 + y) := by
  apply Sys.ext
  intro budget h
  cases budget <;> cases m <;> rfl

example (x y : UInt32) :
    (Message.pair.sysBuild (.const x) (.const y)).eval Env.empty =
      Representation.pack (Message.pair x y) := rfl

example (p : Span.Bounds) :
    (Span.Bounds.low.sysField (.var .here)).eval
      (Env.push Env.empty (Representation.pack p)) = p.low := rfl

example : (reprTy Message).lower.leaves =
    [SSA.word, SSA.flag, SSA.word, SSA.word, SSA.word, SSA.word] := by rfl

example : Representation.decode (α := Option UInt32) (2, (0 : UInt32)) = none := rfl
example : Representation.decode (α := Option UInt32) (0, (1 : UInt32)) = none := rfl
example : Representation.decode (α := Sum Bool UInt32) (1, true, (7 : UInt32)) = none := rfl
example : Representation.decode (α := Option UInt32) (1, (4294967295 : UInt32)) = some (some 4294967295) := rfl

def badTag := sys% () do
  let value := (2, 5)
  match value with
  | none => return 0
  | some x => return x

example : (badTag.denote Env.empty).run Policy.reliable.fallback 1 #[] =
    ([], some (.error .invalidTag)) := rfl

example : ¬badTag.wp Policy.reliable Env.empty #[] [] (fun _ _ _ => True) := by
  simp [badTag, Program.matchOption, Program.wp, Expr.eval, Env.push]

example : True := by
  fail_if_success have _ := sys% (m : Message) do
    match m with
    | Message.empty => return 1
    | Message.word x => return x
    | Message.pair x => return x
  fail_if_success have _ := sys% (m : Message) do
    match m with
    | Message.empty => return 1
    | Message.word x => return x
  fail_if_success have _ := sys% (m : Message) do return Message.word 5
  fail_if_success have _ := sys% (m : Message) do return make Message.word true
  fail_if_success have _ := sys% (m : Option Slice) do return m
  trivial

/-- error: Sys requires a nonrecursive, nonempty, monomorphic data type in Type -/
#guard_msgs in
inductive Recursive where
  | empty
  | child (rest : Recursive)
  deriving Representation

end MLIR.Sys.DataTests
