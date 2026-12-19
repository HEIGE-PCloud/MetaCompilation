ln -sv $out/bin/clang $out/bin/cpp

# Move libclang to 'lib' output
moveToOutput "lib/libclang.*" "$lib"
moveToOutput "lib/libclang-cpp.*" "$lib"
mkdir -p $python/bin $python/share/clang/
declare -a pythonScripts=(
  analyze-build
  git-clang-format
  hmaptool
  intercept-build
  run-clang-tidy
  scan-build-py
  scan-view
  set-xcode-analyzer
)
for pythonScript in "${pythonScripts[@]}"; do
  if [ -e $out/bin/$pythonScript ]; then
    mv $out/bin/$pythonScript $python/bin
  fi
done
mv $out/share/clang/*.py $python/share/clang
# Delete the Perl implementation of scan-build. It doesn’t even work when libexec is in a separate output.
rm -rf $out/bin/scan-build $lib/libexec
rm $out/bin/c-index-test
patchShebangs $python/bin
patchShebangs $python/share/clang/

mkdir -p $dev/bin
cp bin/clang-tblgen $dev/bin
cp bin/clang-tidy-confusable-chars-gen $dev/bin
