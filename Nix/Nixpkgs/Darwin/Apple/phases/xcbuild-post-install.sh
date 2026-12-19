mv $out/usr/* $out
rmdir $out/usr
cp liblinenoise.* $out/lib/

mkdir -p "$xcrun/bin"
ln -s "$out/bin/xcrun" "$xcrun/bin/xcrun"

# xcbuild and xcrun support absolute paths, but they can’t find the SDK with the way it’s set up in
# the store. Fortunately, the combination of `DEVELOPER_DIR` and a plain `SDKROOT` is enough.
wrapProgram "$out/bin/xcbuild" --set SDKROOT macosx
wrapProgram "$out/bin/xcrun" --set SDKROOT macosx
