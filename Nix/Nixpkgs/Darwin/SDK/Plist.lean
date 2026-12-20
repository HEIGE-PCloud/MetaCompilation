module

public import Nixpkgs.Template

open Nix
namespace Nixpkgs.Darwin.SDK

/- The string, array and dictionary fragment of lib.generators.toPlist used by
apple-sdk/common/plists.nix. Each printer receives its current indentation. -/
private abbrev Plist := String → String
private abbrev Fields := List (String × Plist)

private def escape (value : String) :=
  (((value.replace "&" "&amp;").replace "<" "&lt;").replace ">" "&gt;").replace "\"" "&quot;"
    |>.replace "'" "&apos;"

private def str (s : String) : Plist := fun i => i ++ "<string>" ++ escape s ++ "</string>"

private def array (xs : List Plist) : Plist := fun i =>
  i ++ "<array>\n" ++ String.intercalate "\n" (xs.map fun x => x ("\t" ++ i)) ++ "\n" ++ i ++ "</array>"

private def dict (xs : Fields) : Plist := fun i =>
  let entries := xs.mergeSort (fun a b => a.1 <= b.1)
  let body := entries.map fun (k, v) => i ++ "\t<key>" ++ escape k ++ "</key>\n" ++ v ("\t" ++ i)
  i ++ "<dict>\n" ++ String.intercalate "\n" body ++ "\n" ++ i ++ "</dict>"

private def render (x : Plist) :=
  r#"<?xml version="1.0" encoding="UTF-8"?>
<!DOCTYPE plist PUBLIC "-//Apple Computer//DTD PLIST 1.0//EN" "http://www.apple.com/DTDs/PropertyList-1.0.dtd">
<plist version="1.0">
"# ++ x "" ++ "\n</plist>"

private def platformInfo : Plist :=
  let id := str "com.apple.platform.macosx"
  dict [
    ("CFBundleIdentifier", id), ("Identifier", id), ("Description", str "macOS"),
    ("FamilyIdentifier", str "macosx"), ("FamilyName", str "macOS"), ("MinimumSDKVersion", str "14.0"),
    ("Name", str "macosx"), ("Type", str "Platform"), ("Version", str "14.4"),
    ("DefaultProperties", dict [("COMPRESS_PNG_FILES", str "NO"),
      ("DEPLOYMENT_TARGET_SETTING_NAME", str "MACOSX_DEPLOYMENT_TARGET"), ("STRIP_PNG_TEXT", str "NO")])]

private def architecture (id name : String) (setting := "") (real := true) :=
  dict ([("Identifier", str id), ("Name", str name), ("Type", str "Architecture")] ++
    (if setting.isEmpty then [] else [("ArchitectureSetting", str setting)]) ++
    (if real then [("RealArchitectures", array [str "arm64"])] else []))

private def architectures := array [
  architecture "Standard" "Standard Architectures (Apple Silicon)" "ARCHS_STANDARD",
  architecture "Universal" "Universal (Apple Silicon)" "ARCHS_STANDARD_32_64_BIT",
  architecture "Native" "Native Architecture of Build Machine" "NATIVE_ARCH_ACTUAL" false,
  architecture "Standard64bit" "Apple Silicon" "ARCHS_STANDARD_64_BIT",
  architecture "arm64" "Apple Silicon" "" false,
  architecture "Standard_Including_64_bit" "Standard Architectures (including 64-bit)" "ARCHS_STANDARD_INCLUDING_64_BIT"]

private def packageId (name : String) := str ("com.apple.package-type." ++ name)

private def executable := str "$(EXECUTABLE_PREFIX)$(PRODUCT_NAME)$(EXECUTABLE_VARIANT_SUFFIX)$(EXECUTABLE_SUFFIX)"
private def wrapper := str "$(WRAPPER_PREFIX)$(PRODUCT_NAME)$(WRAPPER_SUFFIX)"

private def packageType (id name file : String) (settings : Fields) (launch := "") (parent := "") :=
  let ref := if id.startsWith "wrapper" then "$(WRAPPER_NAME)" else "$(EXECUTABLE_NAME)"
  let product := dict ([("FileType", str file), ("Name", str ref)] ++
    (if launch.isEmpty then [] else [("IsLaunchable", str launch)]))
  dict ([("Identifier", packageId id), ("Type", str "PackageType"), ("Name", str name),
    ("DefaultBuildSettings", dict settings), ("ProductReference", product)] ++
    (if parent.isEmpty then [] else [("BasedOn", packageId parent)]))

private def wrapperSettings : Fields :=
  let paths := [
    ("EXECUTABLE_FOLDER_PATH", "MacOS"), ("INFOPLIST_PATH", "Info.plist"), ("PKGINFO_PATH", "PkgInfo"),
    ("PBDEVELOPMENTPLIST_PATH", "pbdevelopment.plist"), ("VERSIONPLIST_PATH", "version.plist"),
    ("PUBLIC_HEADERS_FOLDER_PATH", "Headers"), ("PRIVATE_HEADERS_FOLDER_PATH", "PrivateHeaders"),
    ("EXECUTABLES_FOLDER_PATH", "Executables"), ("FRAMEWORKS_FOLDER_PATH", "Frameworks"),
    ("SHARED_FRAMEWORKS_FOLDER_PATH", "SharedFrameworks"), ("SHARED_SUPPORT_FOLDER_PATH", "SharedSupport"),
    ("UNLOCALIZED_RESOURCES_FOLDER_PATH", "Resources"), ("PLUGINS_FOLDER_PATH", "PlugIns")]
  paths.map (fun (k, path) => (k, str ("$(CONTENTS_FOLDER_PATH)/" ++ path))) ++ [
    ("WRAPPER_SUFFIX", str ".bundle"), ("WRAPPER_NAME", wrapper),
    ("CONTENTS_FOLDER_PATH", str "$(WRAPPER_NAME)/Contents"), ("EXECUTABLE_NAME", executable),
    ("EXECUTABLE_PATH", str "$(EXECUTABLE_FOLDER_PATH)/$(EXECUTABLE_NAME)"),
    ("INFOSTRINGS_PATH", str "$(LOCALIZED_RESOURCES_FOLDER_PATH)/InfoPlist.strings"),
    ("LOCALIZED_RESOURCES_FOLDER_PATH", str "$(UNLOCALIZED_RESOURCES_FOLDER_PATH)/$(DEVELOPMENT_LANGUAGE).lproj"),
    ("DOCUMENTATION_FOLDER_PATH", str "$(LOCALIZED_RESOURCES_FOLDER_PATH)/Documentation"),
    ("SCRIPTS_FOLDER_PATH", str "$(UNLOCALIZED_RESOURCES_FOLDER_PATH)/Scripts")]

private def packageTypes : Plist :=
  let settings := [("EXECUTABLE_NAME", executable), ("EXECUTABLE_PATH", str "$(EXECUTABLE_NAME)")]
  let mach (kind name : String) :=
    packageType ("mach-o-" ++ kind) ("Mach-O " ++ name) ("compiled.mach-o." ++ kind) settings
  array [mach "executable" "Executable", mach "objfile" "Object File", mach "dylib" "Dynamic Library",
    packageType "static-library" "Mach-O Static Library" "archive.ar"
      (settings ++ [("EXECUTABLE_PREFIX", str "lib"), ("EXECUTABLE_SUFFIX", str ".a")]) "NO",
    packageType "wrapper" "Wrapper" "wrapper.cfbundle" wrapperSettings "NO",
    packageType "wrapper.application" "Application Wrapper" "wrapper.application"
      [("GENERATE_PKGINFO_FILE", str "YES")] "YES" "wrapper"]

private def productId (name : String) := str ("com.apple.product-type." ++ name)

private def productType (id name pkg : String) (properties : Fields := []) (extra : Fields := []) :=
  dict ([("Identifier", productId id), ("Type", str "ProductType"), ("Name", str name),
    ("PackageTypes", array [packageId pkg])] ++ extra ++
    (if properties.isEmpty then [] else [("DefaultBuildProperties", dict properties)]))

private def productTypes : Plist :=
  let link := [("FRAMEWORK_FLAG_PREFIX", str "-framework"), ("LIBRARY_FLAG_PREFIX", str "-l"),
    ("LIBRARY_FLAG_NOSPACE", str "YES")]
  let common := link ++ [("FULL_PRODUCT_NAME", str "$(EXECUTABLE_NAME)"), ("REZ_EXECUTABLE", str "YES"),
    ("EXECUTABLE_SUFFIX", str ".$(EXECUTABLE_EXTENSION)"), ("STRIP_STYLE", str "debugging")]
  let dynamic := common ++ [("MACH_O_TYPE", str "mh_dylib"), ("EXECUTABLE_EXTENSION", str "dylib"),
    ("DYLIB_COMPATIBILITY_VERSION", str "1"), ("DYLIB_CURRENT_VERSION", str "1"),
    ("GCC_INLINES_ARE_PRIVATE_EXTERN", str "YES"), ("CODE_SIGNING_ALLOWED", str "YES"),
    ("CODE_SIGNING_REQUIRED", str "NO")]
  let archive := common ++ [("MACH_O_TYPE", str "staticlib"), ("EXECUTABLE_PREFIX", str "lib"),
    ("EXECUTABLE_EXTENSION", str "a"), ("SEPARATE_STRIP", str "YES"), ("CLANG_ENABLE_MODULE_DEBUGGING", str "NO")]
  let bundle (id : String) := productType id "Bundle" "wrapper" (link ++ [
    ("FULL_PRODUCT_NAME", str "$(WRAPPER_NAME)"), ("MACH_O_TYPE", str "mh_bundle"),
    ("WRAPPER_PREFIX", str ""), ("WRAPPER_SUFFIX", str ".$(WRAPPER_EXTENSION)"),
    ("WRAPPER_EXTENSION", str "bundle"), ("WRAPPER_NAME", wrapper), ("STRIP_STYLE", str "non-global")])
    [("IsWrapper", str "YES"), ("HasInfoPlist", str "YES"), ("HasInfoPlistStrings", str "YES")]
  array [
    productType "tool" "Command-line Tool" "mach-o-executable",
    productType "objfile" "Object File" "mach-o-objfile",
    productType "library.dynamic" "Dynamic Library" "mach-o-dylib" dynamic,
    productType "library.static" "Static Library" "static-library" archive,
    bundle "bundle",
    productType "application" "Application" "wrapper.application" [
      ("MACH_O_TYPE", str "mh_execute"), ("WRAPPER_SUFFIX", str ".$(WRAPPER_EXTENSION)"),
      ("WRAPPER_EXTENSION", str "app")] [("BasedOn", productId "bundle")],
    bundle "framework"]

public structure Files where
  info : SourceRef
  toolchain : SourceRef
  architectures : SourceRef
  packageTypes : SourceRef
  productTypes : SourceRef

public def Files.collect {m : Type → Type} [Monad m] (text : String → String → m SourceRef) : m Files := do
  let toolchain := dict [("Identifier", str "com.apple.dt.toolchain.XcodeDefault")]
  return {
    info := ← text "Info.plist" (render platformInfo)
    toolchain := ← text "ToolchainInfo.plist" (render toolchain)
    architectures := ← text "Architectures.xcspec" (render SDK.architectures)
    packageTypes := ← text "PackageTypes.xcspec" (render SDK.packageTypes)
    productTypes := ← text "ProductTypes.xcspec" (render SDK.productTypes) }

end Nixpkgs.Darwin.SDK
