module

import SyntheticSupport

open Nix Nixpkgs Synth

namespace Synth
private def Case.graph (c : Case) (files : List SourceRef) : Except String Graph := do
  let declarations : Define Unit := do
    for i in [:c.count] do
      let _ ← Define.recipe (key i) fun _ => c.template files i false
  let defs := (declarations.run {}).2
  let g ← defs.graph
  if let some i := c.changed then
    return fun requested => do
      if requested == key i then return some (← (c.template files i true).node defs.name)
      g requested
  return g

private def general : Run := fun c files handle => do
  let graph ← IO.ofExcept (c.graph (files.map .known))
  let program ← IO.ofExcept ((graph.schedule (c.roots.map key)).mapError toString)
  return (← program.toPlan.run handle, program.size)
end Synth

public def main := bench Synth.general
