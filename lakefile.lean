import Lake

open System Lake DSL

package MetaCompilation where version := v!"0.1.0"

lean_lib MetaCompilation

@[default_target] lean_exe metacompilation where root := `Main
