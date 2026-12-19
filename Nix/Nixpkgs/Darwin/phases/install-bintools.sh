mkdir -p $out/bin $out/nix-support

wrap() {
  local dst="$1"
  local wrapper="$2"
  export prog="$3"
  export use_response_file_by_default=1
  substituteAll "$wrapper" "$out/bin/$dst"
  chmod +x "$out/bin/$dst"
}
echo $bintools_bin > $out/nix-support/orig-bintools

ldPath="@binutils@/bin"
for binary in objdump objcopy size strings as ar nm gprof dwp c++filt addr2line \
    ranlib readelf elfedit dlltool dllwrap windmc windres; do
  if [ -e $ldPath/${binary} ]; then
    ln -s $ldPath/${binary} $out/bin/${binary}
  fi
done

if [ -e ${ld:-$ldPath/ld} ]; then
  wrap ld @ld-wrapper.sh@ ${ld:-$ldPath/ld}
fi

for variant in $ldPath/ld.*; do
  basename=$(basename "$variant")
  wrap $basename @ld-wrapper.sh@ $variant
done
