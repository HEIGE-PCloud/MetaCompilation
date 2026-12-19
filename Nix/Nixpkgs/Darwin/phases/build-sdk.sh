runHook preBuild
mkdir -p System/Library/PrivateFrameworks/CoreSymbolication.framework/Versions/A/Headers
ln -s Versions/Current/Headers System/Library/PrivateFrameworks/CoreSymbolication.framework/Headers
cp '@headers@/include/'*.h System/Library/PrivateFrameworks/CoreSymbolication.framework/Versions/A/Headers
@removePackages@
echo "Removing the following dylibs from the libSystem reexported libraries list: /usr/lib/system/libcorecrypto.dylib"
for libSystem in libSystem.B.tbd libSystem.B_asan.tbd; do
  # tbd-v5 is a JSON-based format, which can be manipulated by `jq`.
  llvm-readtapi --filetype=tbd-v5 usr/lib/$libSystem \
  | jq --argjson libs '["/usr/lib/system/libcorecrypto.dylib"]' '
    if .libraries then
      .libraries[] |= select(.install_names[] | any([.] | inside($libs)) | not)
    else
      .
    end
    | .main_library.reexported_libraries[].names[] |= select([.] | inside($libs) | not)
  ' > usr/lib/$libSystem~
  # Convert libSystem back to tbd-v4 because not all tooling supports the JSON-based format yet.
  llvm-readtapi --filetype=tbd-v4 usr/lib/$libSystem~ -o usr/lib/$libSystem
  rm usr/lib/$libSystem~
done
@propagate@
runHook postBuild
