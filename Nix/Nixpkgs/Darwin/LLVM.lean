module

public import Nixpkgs.Darwin.LLVM.Tools
public import Nixpkgs.Darwin.LLVM.Runtime

open Nix Nixpkgs.Darwin.Stage1
namespace Nixpkgs.Darwin.LLVM

/-- Build once in the transitional Clang environment, then again in stage 3
against the rebuilt SDK libraries and with LLVM and ld64 checks enabled. -/
public def define (c : Context) (noCC : BuildEnv) (files : Files) (p : Inputs) :
    Define Results := do
  let repo ← monorepo c.fetchEnv
  let tblgen ← tablegen c noCC files p repo
  let llvm ← Define.named "llvm" (libllvm c noCC files p repo tblgen)
  let clang ← Define.named "clang" (libclang c noCC files p repo tblgen llvm)
  let ld64 ← linker c noCC files p llvm
  let tools ← cctools c files p llvm clang ld64
  let bin ← binutils noCC llvm clang ld64 tools p.makeWrapper
  return {clang, llvm, tblgen, ld64, cctools := tools, binutils := bin}

end Nixpkgs.Darwin.LLVM
