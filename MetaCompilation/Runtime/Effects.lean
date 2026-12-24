module
public import MetaCompilation.Runtime.Execution

namespace MetaCompilation.Runtime
@[expose] public section

inductive Request where
  | allocate (words : UInt32)
  | foreign (name : String) (x y : UInt32)
  | call (name : String) (args : List Word) (before : Heap)

abbrev Request.Reply : Request → Type
  | .allocate _ => Bool
  | .foreign .. => UInt32
  | .call .. => Outcome

abbrev Event := Sigma Request.Reply
/-- Newest event first, so extending the history is constant time. -/
abbrev History := List Event

/-- A policy must admit a reply for every request. This prevents a policy
with no possible executions from certifying an unsafe program. -/
structure Policy where
  permits : History → (q : Request) → q.Reply → Prop
  fallback : ∀ h q, {answer : q.Reply // permits h q answer}

abbrev Policy.Handler (p : Policy) := ∀ h q, {answer : q.Reply // p.permits h q answer}

def Policy.reliable : Policy where
  permits _ q := match q with
    | .allocate _ => fun ok => ok = true
    | .foreign .. => fun _ => True
    | .call .. => fun _ => True
  fallback _ q := match q with
    | .allocate _ => ⟨true, rfl⟩
    | .foreign .. => ⟨0, trivial⟩
    | .call _ _ before => ⟨.ok (0, before), trivial⟩

def Policy.unrestricted : Policy where
  permits _ _ _ := True
  fallback _ q := ⟨(Policy.reliable.fallback [] q).val, trivial⟩

end
end MetaCompilation.Runtime
