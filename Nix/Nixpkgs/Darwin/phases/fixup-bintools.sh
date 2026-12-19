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
printWords @binutils@ @libSystem@ > $out/nix-support/propagated-user-env-packages
export hardening_unsupported_flags=""
if [[ "$($ldPath/ld -z now 2>&1 || true)" =~ un(recognized|known)\ option ]]; then
  hardening_unsupported_flags+=" bindnow"
fi
if [[ "$($ldPath/ld -z relro 2>&1 || true)" =~ un(recognized|known)\ option ]]; then
  hardening_unsupported_flags+=" relro"
fi
wrap strip @gnu-binutils-strip-wrapper.sh@ \
  "@binutils@/bin/strip"
echo "export ZERO_AR_DATE=1" >> $out/nix-support/setup-hook
for flags in "$out/nix-support"/*flags*; do
  substituteInPlace "$flags" --replace $'\n' ' '
done

substituteAll @add-flags.sh@ $out/nix-support/add-flags.sh
substituteAll @add-hardening.sh@ $out/nix-support/add-hardening.sh
substituteAll @utils.bash@ $out/nix-support/utils.bash
substituteAll @darwin-sdk-setup.bash@ $out/nix-support/darwin-sdk-setup.bash
substituteAll @add-darwin-ldflags-before.sh@ $out/nix-support/add-local-ldflags-before.sh
