module
public import MetaCompilation.Program
public import MLIR.Sys.Compile

namespace MLIR.Sys
@[expose] public section

def language : MetaCompilation.IndexedLanguage (List Ty) Ty where
  Code := Program
  Inputs := Env
  Meaning a := Sys (Value a)
  eval e ρ := e.denote ρ
  Config := Policy × SSA.Target
  supports e c := e.Supported c.1 c.2

abbrev Pass := MetaCompilation.IndexedPass language

structure Replacement (code : Program Γ a) (P : Env Γ → Heap → Prop) where
  program : Program Γ a
  correct : ∀ ρ h, P ρ h → ∀ n, (program.denote ρ).observe n h = (code.denote ρ).observe n h
  preserves : ∀ p t, code.Supported p t → program.Supported p t

def Replacement.ofPass (code : Program Γ a) (opt : Pass) : Replacement code P where
  program := opt.rewrite code
  correct ρ h _ n := congrArg (fun e : Sys (Value a) => e.observe n h) (opt.sound code ρ)
  preserves p t := opt.preserves code (p, t)

def Replacement.bind {code : Program Γ a} (r : Replacement code P) (next : Program (a :: Γ) b) :
    Replacement (.bind code next) P where
  program := .bind r.program next
  correct ρ h pre n := by
    simp only [Program.denote, Bind.bind, Sys.bind, r.correct ρ h pre n]
  preserves p t h := ⟨r.preserves p t h.1, h.2⟩

def Certified.replace (src : Certified Γ a p P Q) (r : Replacement src.program P) :
    Certified Γ a p P Q where
  program := r.program
  correct := by
    intro ρ h pre n
    rw [r.correct ρ h pre]
    exact src.correct ρ h pre n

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
end MLIR.Sys
