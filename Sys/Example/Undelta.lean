import Sys.Stream
import Sys.Target.MLIR.CLI

/-! Reconstruct byte values from successive differences modulo 256.
For example, bytes [100, 1, 254] decode to [100, 101, 99]. -/
open MetaCompilation.Runtime Sys Sys.Target.MLIR

def undelta : Sys.Stream.Step UInt8 where
  program := sys% (input : UInt8 × UInt32) do
    let next := fst input + intCast UInt8 (snd input)
    return (next, some (intCast UInt32 next))
  model := fun (prev, x) =>
    let next := prev + x.toUInt8
    (next, some next.toUInt32)
  correct := by
    rintro ⟨prev, x⟩ ρ h hist p input
    apply Program.wp_sound
    simp only [Program.wp, Expr.eval, Env.push, input]
    exact ⟨rfl, trivial, trivial⟩

def main : IO Unit := IO.println (CLI.stream 0 undelta)
