module

public import Nixpkgs.Darwin.Final

namespace Nixpkgs.Darwin

/-- Run the same declarations with symbolic runtime inputs for all named roots. -/
public def catalogDefinitions : Definitions :=
  let src := Id.run <| Sources.templates (pure ∘ SourceRef.file)
    (SourceRef.text "mirrors-list" mirrorsList) (.param "removePackages")
  let files := Id.run <| FinalFiles.templates (pure ∘ SourceRef.file) (fun n t => pure (.text n t))
  (declarations (.param "storeDir") src files).2.get

end Nixpkgs.Darwin
