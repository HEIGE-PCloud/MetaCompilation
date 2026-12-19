runHook preUnpack

mkdir "$sourceRoot"
for src in "${srcs[@]}"; do
  destFilename=$(basename "$src")
  cp "$src" "$sourceRoot/${src#*-}"
done

runHook postUnpack
