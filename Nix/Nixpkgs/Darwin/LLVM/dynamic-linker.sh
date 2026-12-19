touch "$out/nix-support/libc-ldflags"
echo "-L@libSystem@/lib" >> $out/nix-support/libc-ldflags

echo "@libSystem@" > $out/nix-support/orig-libc
echo "@libSystem@" > $out/nix-support/orig-libc-dev
if [[ -z ${dynamicLinker+x} ]]; then
  echo "Don't know the name of the dynamic linker for platform 'arm64-apple-darwin', so guessing instead." >&2
  local dynamicLinker="@libSystem@/lib/ld*.so.?"
fi
dynamicLinker=($dynamicLinker)

case ${#dynamicLinker[@]} in
  0) echo "No dynamic linker found for platform 'arm64-apple-darwin'." >&2;;
  1) echo "Using dynamic linker: '$dynamicLinker'" >&2;;
  *) echo "Multiple dynamic linkers found for platform 'arm64-apple-darwin'." >&2;;
esac

if [ -n "${dynamicLinker-}" ]; then
  echo $dynamicLinker > $out/nix-support/dynamic-linker

  printf "export LD_DYLD_PATH=%q\n" "$dynamicLinker" >> $out/nix-support/setup-hook

fi
