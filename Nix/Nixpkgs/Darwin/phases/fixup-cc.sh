touch "$out/nix-support/cc-cflags"
touch "$out/nix-support/cc-ldflags"
if [[ -f "$bintools/nix-support/dynamic-linker" ]]; then
  ln -s "$bintools/nix-support/dynamic-linker" "$out/nix-support"
fi
if [[ -f "$bintools/nix-support/dynamic-linker-m32" ]]; then
  ln -s "$bintools/nix-support/dynamic-linker-m32" "$out/nix-support"
fi
touch "$out/nix-support/libc-cflags"
touch "$out/nix-support/libc-ldflags"
echo "-B@libSystem@/lib/" >> $out/nix-support/libc-crt1-cflags
include "-idirafter" "@libSystem@/include" >> $out/nix-support/libc-cflags

echo "@libSystem@" > $out/nix-support/orig-libc
echo "@libSystem@" > $out/nix-support/orig-libc-dev
touch "$out/nix-support/libcxx-cxxflags"
touch "$out/nix-support/libcxx-ldflags"
include -cxx-isystem "@libcxx@/include/c++/v1" >> $out/nix-support/libcxx-cxxflags
echo "-stdlib=libc++" >> $out/nix-support/libcxx-ldflags
ccLDFlags=()
ccCFlags=()
if [ -e "@clangLib@/lib64" -a ! -L "@clangLib@/lib64" ]; then
  ccLDFlags+=("-L@clangLib@/lib64")
  ccCFlags+=("-B@clangLib@/lib64")
fi
ccLDFlags+=("-L@clangLib@/lib")
ccCFlags+=("-B@clangLib@/lib")

echo "${ccLDFlags[*]}" >> $out/nix-support/cc-ldflags
echo "${ccCFlags[*]}" >> $out/nix-support/cc-cflags
echo "-L@libcxx@/lib" >> $out/nix-support/cc-ldflags
export hardening_unsupported_flags="fortify3 pacret shadowstack stackclashprotection zerocallusedregs"
echo "-fno-omit-frame-pointer -mno-omit-leaf-frame-pointer" >> $out/nix-support/cc-cflags-before
for flags in "$out/nix-support"/*flags*; do
  substituteInPlace "$flags" --replace-quiet $'\n' ' '
done

substituteAll @add-flags.sh@ $out/nix-support/add-flags.sh
substituteAll @add-hardening.sh@ $out/nix-support/add-hardening.sh
substituteAll @utils.bash@ $out/nix-support/utils.bash
substituteAll @darwin-sdk-setup.bash@ $out/nix-support/darwin-sdk-setup.bash
# Escape twice: once for this script, once for the one it gets substituted into.
export machineFlags=''
export defaultTarget=arm64-apple-darwin
export explicitAbiValue=
substituteAll @add-clang-cc-cflags-before.sh@ $out/nix-support/add-local-cc-cflags-before.sh
rsrc="$out/resource-root"
mkdir "$rsrc"
echo "-resource-dir=$rsrc" >> $out/nix-support/cc-cflags
ln -s "@clangLib@/lib/clang/21/include" "$rsrc"
ln -s "@compilerRt@/lib" "$rsrc/lib"
ln -s "@compilerRt@/share" "$rsrc/share"
