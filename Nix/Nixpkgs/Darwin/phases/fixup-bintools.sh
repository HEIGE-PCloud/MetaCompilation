@dynamic-linker@printWords @binutils@ @libSystem@ > $out/nix-support/propagated-user-env-packages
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
