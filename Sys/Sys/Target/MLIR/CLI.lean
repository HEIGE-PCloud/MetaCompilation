module

import Sys.Target.MLIR.CLI.Runtime
public import Sys.Target.MLIR.Compile
public import Sys.Slice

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
