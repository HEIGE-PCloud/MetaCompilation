mkdir -p $out/bin $out/lib
ln -s $out $lib
for tool in addr2line ar c++filt dwarfdump dsymutil nm objcopy objdump otool size strings strip; do
  cctoolsTool=${tool//-/_}
  toolsrc="@tools@/bin/$cctoolsTool"
  if [ -e "$toolsrc" ]; then
    ln -s "$toolsrc" $out/bin/llvm-$tool
  fi
done
ln -s @tools@/bin/dsymutil $out/bin/dsymutil
ln -s @tools@/bin/llvm-readtapi $out/bin/llvm-readtapi
ln -s @tools@/lib/libLLVM* $out/lib
