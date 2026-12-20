module

public import Nix.ReadOnly

open Nix
namespace BenchSupport

@[extern "mc_sha256"] public opaque sha256 (b : @& ByteArray) : ByteArray
@[extern "mc_executable"] private opaque executable (p : @& String) : IO Bool

private partial def sourceTree (path : System.FilePath) : IO ReadOnly.Source := do
  match (← path.symlinkMetadata).type with
  | .dir =>
    let entries := (← path.readDir).toList.mergeSort fun a b => a.fileName <= b.fileName
    return .directory (← entries.mapM fun e => do return (e.fileName, ← sourceTree e.path))
  | .file => return .regular (← IO.FS.readBinFile path) (← executable path.toString)
  | _ => throw (IO.userError s!"unsupported source type at {path}")

public def addFile (ctx : ReadOnly.Context) (root : System.FilePath) (file : String) : IO StorePath := do
  let path := root / file
  let some name := path.fileName | throw (IO.userError s!"bad source {file}")
  IO.ofExcept (ReadOnly.sourcePath ctx name (← sourceTree path))

public def compute (ctx : ReadOnly.Context) (trace : Bool) (job : Recipe) : StateT ReadOnly.State IO Output := do
  let ((output, bytes), state) ← IO.ofExcept ((ReadOnly.compute ctx job).run (← get))
  set state
  if trace then
    IO.println (Lean.Json.arr #[.str (output.drv.val.path ctx.dir), .str bytes]).compress
  return output

end BenchSupport
