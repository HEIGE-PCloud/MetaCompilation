module

public import Nixpkgs.Codegen.Schedule

open Nix
namespace Nixpkgs.Codegen
@[expose] public section

/-- A pure environment for interpreting the residual language independently
of any emitted code, store effects or source-file IO. -/
structure Environment where
  source : SourceRef → StorePath
  parameter : String → String

def Piece.eval (env : Environment) (get : Fin n → Output) : Piece n → Fragment
  | .text t => .text t
  | .parameter k => .text (env.parameter k)
  | .source p => .source (env.source p)
  | .output i prefs required =>
    let o := prefs.foldl (fun v name => (v.select? name).getD v) (get i)
    fragment o required

def Field.eval (env : Environment) (get : Fin n → Output) : Field n → Attr
  | .literal value => .literal value
  | .str parts => .str ⟨parts.map (Piece.eval env get)⟩
  | .array xs => .array (xs.map (eval env get))
  | .obj xs => .obj (xs.map fun x => (x.1, eval env get x.2))
decreasing_by
  all_goals
    rename_i h
    have := List.sizeOf_lt_of_mem h
    simp_wf
    first | omega | (cases x; simp_all; omega)

def Job.eval (job : Job n) (env : Environment) (get : Fin n → Output) : Recipe :=
  let field (xs : List (Piece n)) : BuildString := ⟨xs.map (Piece.eval env get)⟩
  { name := job.name, system := job.system, fixed := job.fixed, extraOutputs := job.extraOutputs
    builder := field job.builder, args := job.args.map field
    env := job.env.map fun (k, v) => (k, field v)
    structuredAttrs := job.structuredAttrs.map fun xs =>
      xs.map fun (k, v) => (k, Field.eval env get v) }

/-- Retain the schedule's original slots and effect order. -/
def instantiate (env : Environment) : Graph.ScheduleOf Job n → Graph.Schedule n
  | .empty => .empty
  | .push prev name node args =>
    .push (instantiate env prev) name ⟨node.deps, fun get => derivation (node.build.eval env get)⟩ args

def interpret (p : Graph.ProgramOf Job) (env : Environment) : Plan (List Output) :=
  Graph.Program.toPlan ⟨p.size, instantiate env p.schedule, p.targets⟩

theorem run_interpret {m : Type → Type} [Monad m] [LawfulMonad m] (handle : Recipe → m Output)
    (p : Graph.ProgramOf Job) (env : Environment) :
    (interpret p env).run handle =
      ((instantiate env p.schedule).eval handle >>= fun vs => pure (p.targets.map vs.get)) :=
  Graph.Program.run_toPlan handle ⟨p.size, instantiate env p.schedule, p.targets⟩

end
end Nixpkgs.Codegen
