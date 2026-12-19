pushd $out/bin
# undo shell wrapper as meson tools are called with python
for i in *; do
  mv ".$i-wrapped" "$i"
done
popd

# Do not propagate Python
rm $out/nix-support/propagated-build-inputs

substituteInPlace "$out/share/bash-completion/completions/meson" \
  --replace-fail "python3 -c " "@python@ -c "
