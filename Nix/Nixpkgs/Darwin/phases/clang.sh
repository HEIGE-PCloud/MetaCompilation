mkdir -p $out
ln -s $out $lib
ln -s @tools@/bin       $out/bin
ln -s @tools@/include   $out

# The version of clang in the bootstrap tools may be different from the default, but that’s okay.
# Symlink its resource-dir to the default version just to get past the first stage.
if (( $(ls "$clangLib" | wc -l) > 1 )); then
  echo "Multiple LLVM versions were found at "$clangLib", but there must only be one used when building the stdenv." >&2
  exit 1
fi
mkdir -p $out/lib/clang
ln -s @tools@/lib/clang/$(ls -1 @tools@/lib/clang) $out/lib/clang/21
