module

public import Sys.Pass
public import Sys.Target.MLIR.Compile

open MetaCompilation.Runtime MLIR

namespace Sys.Target.MLIR
@[expose] public section

/-- Per-input validation and global passes share a compilation theorem.
The result still refers to the original program and contract. -/
def compileReplacement (t : SSA.Target) (src : Certified Γ a p P Q)
    (r : Replacement src.program P) (support : src.program.Supported p t := by sys_support) :
    Compiled t src :=
  let compiled := compile t (src.replace r) (r.preserves p t support)
  { target := compiled.target
    refines := by
      intro handler ρ h pre fit
      obtain ⟨n, x, h', hist, run, post, result⟩ := compiled.refines handler ρ h pre fit
      refine ⟨n, x, h', hist, ?_, post, result⟩
      unfold Sys.run
      rw [← r.correct ρ h pre n]
      exact run }

def compileOptimized (t : SSA.Target) (src : Certified Γ a p P Q) (opt : Pass)
    (support : src.program.Supported p t := by sys_support) : Compiled t src :=
  compileReplacement t src (.ofPass _ opt) support

end
end Sys.Target.MLIR
