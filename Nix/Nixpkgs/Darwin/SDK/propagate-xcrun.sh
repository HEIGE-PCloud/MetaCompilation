specspath=$out/Library/Xcode/Specifications
toolchainsPath=$out/Toolchains/XcodeDefault.xctoolchain
mkdir -p "$specspath" "$toolchainsPath"

# xcbuild expects to find things relative to the plist locations. If these are linked instead of copied,
# it won’t find any platforms or SDKs.
cp '@Info.plist@' "$platformPath/Info.plist"
cp '@ToolchainInfo.plist@' "$toolchainsPath/ToolchainInfo.plist"

for spec in '@xcbuild@/Library/Xcode/Specifications/'*; do
  ln -s "$spec" "$specspath/$(basename "$spec")"
done
cp '@Architectures.xcspec@' "$specspath/Architectures.xcspec"
cp '@PackageTypes.xcspec@' "$specspath/PackageTypes.xcspec"
cp '@ProductTypes.xcspec@' "$specspath/ProductTypes.xcspec"

mkdir -p "$out/usr/bin"
ln -s '@xcrun@/bin/xcrun' "$out/usr/bin/xcrun"

# Include `libtool` in the toolchain, so `xcrun -find libtool` can find it without requiring `cctools.libtool`
# as a `nativeBuildInput`.
mkdir -p "$toolchainsPath/usr/bin"
if [ -e '@libtool@/bin/libtool' ]; then
  ln -s '@libtool@/bin/libtool' "$toolchainsPath/usr/bin/libtool"
fi

# Include additional binutils required by some packages (such as Chromium).
for tool in lipo nm otool size strip; do
  if [ -e '@binutils@/bin/'$tool ]; then
    ln -s '@binutils@/bin/'$tool "$toolchainsPath/usr/bin/$tool"
  fi
done
