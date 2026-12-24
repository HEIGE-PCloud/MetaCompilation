module

import Sys.Target.MLIR.CLI.Runtime
public import Sys.Target.MLIR.Compile
public import Sys.Map

/-! Native entry points for 64-bit POSIX targets. Argument conversion and
I/O are trusted MLIR adapters. Their Lean signatures constrain both the
source ABI and the precondition under which the algorithm was certified. -/
open MetaCompilation.Runtime
open MLIR

namespace Sys.Target.MLIR.CLI
public section

def pair {src : Certified [.u32, .u32] .u32 Policy.unrestricted (fun _ _ => True) Q}
    (app : Compiled .p64 src) : String :=
  SSA.emitModule .p64 (app.target.emitDefs "sys_pair" ++ Runtime.common ++ Runtime.number ++
    Runtime.pair)

@[expose] def input (ρ : Env [.slice]) (h : Heap) := ∃ xs, (ρ .here).Models h xs

/-- The adapter reads the whole input buffer after the algorithm. -/
@[expose] def ReturnsBuffer (Q : Env [.slice] → Heap → Post Unit) : Prop :=
  ∀ ρ h xs after events, (ρ .here).Models h xs → Q ρ h () after events → input ρ after

/-- Emit one low byte per word with no formatting or trailing newline. -/
def filter {src : Certified [.slice] .unit Policy.unrestricted input Q}
    (app : Compiled .p64 src) (_ready : ReturnsBuffer Q) : String :=
  SSA.emitModule .p64 (app.target.emitDefs "sys_filter" ++ Runtime.common ++ Runtime.buffer ++
    Runtime.filter)

/-- Compile a certified word transformation as a binary stdin/stdout filter.
The traversal theorem supplies the adapter's buffer postcondition. -/
def map (fn : PureFn UInt32 UInt32) : String :=
  filter (compile .p64 (Slice.mapSpec fn Policy.unrestricted).certify) (by
    intro ρ h xs after events before post
    exact ⟨_, post.2.2.2 xs before⟩)

def inplace {src : Certified [.slice] .unit Policy.unrestricted input Q}
    (app : Compiled .p64 src) : String :=
  SSA.emitModule .p64 (app.target.emitDefs "sys_inplace" ++ Runtime.common ++ Runtime.number ++ Runtime.buffer ++
    Runtime.inplace)

def text {src : Certified [.slice] .u32 Policy.unrestricted input Q}
    (app : Compiled .p64 src) : String :=
  SSA.emitModule .p64 (app.target.emitDefs "sys_text" ++ Runtime.common ++ Runtime.buffer ++
    Runtime.text)

end
end Sys.Target.MLIR.CLI
