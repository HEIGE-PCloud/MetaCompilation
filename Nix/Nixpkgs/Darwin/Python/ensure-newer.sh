postUnpackHooks+=(_ensureNewerSources)
_ensureNewerSources() {
  local r=$sourceRoot
  # Avoid passing option-looking directory to find. The example is diffoscope-269:
  #   https://salsa.debian.org/reproducible-builds/diffoscope/-/issues/378
  [[ $r == -* ]] && r="./$r"
  '@findutils@/bin/find' "$r" \
    '!' -newermt '1980-01-01' -exec touch -h -d '1980-01-02' '{}' '+'
}
