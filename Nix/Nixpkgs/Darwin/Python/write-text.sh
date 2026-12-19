target=$out$destination
mkdir -p "$(dirname "$target")"

if [ -e "$textPath" ]; then
  mv "$textPath" "$target"
else
  printf "%s" "$text" > "$target"
fi

if [ -n "$executable" ]; then
  chmod +x "$target"
fi

eval "$checkPhase"
