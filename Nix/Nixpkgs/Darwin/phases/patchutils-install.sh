for bin in $out/bin/*; do
  if [[ ! -h "$bin" ]]; then
    wrapProgram "$bin" \
      --prefix PATH : "$out/bin"
  fi
done
