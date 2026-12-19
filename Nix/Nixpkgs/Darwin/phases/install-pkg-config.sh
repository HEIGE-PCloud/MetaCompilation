mkdir -p $out/bin $out/nix-support
wrap() {
  local dst="$1"
  local wrapper="$2"
  export prog="$3"
  # Do not take variables from env but substitute them explicitly
  # to prepare for structuredAttrs
  # Avoid using a nested derivation since we need to substitute $out
  substitute "$wrapper" "$out/bin/$dst" \
    --replace-fail "@suffixSalt@" "arm64_apple_darwin" \
    --replace-fail "@shell@" "@bash@" \
    --replace-fail "@prog@" "$prog" \
    --replace-fail "@out@" "$out" \
    --replace-fail "@addFlags@" ""

  chmod +x "$out/bin/$dst"
}

echo $pkg-config > $out/nix-support/orig-pkg-config

wrap @program@ @wrapper@ "@pkg@/bin/@program@"
ln -s @pkg@/share $out/share
