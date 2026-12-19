mkdir -p $out/bin $out/include

for tool in addr2line ar c++filt dwarfdump dsymutil nm objcopy objdump otool size strings strip; do
  # Translate between LLVM and traditional tool names (e.g., `c++filt` versus `cxxfilt`).
  cctoolsTool=${tool//-/_}
  llvmTool=${tool//++/xx}

  # Some tools aren’t prefixed (like `dsymutil`).
  llvmPath="@llvm@/bin"
  if [ -e "$llvmPath/llvm-$llvmTool" ]; then
    llvmTool=llvm-$llvmTool
  elif [ -e "$llvmPath/$llvmTool" ]; then
    llvmTool=$llvmTool
  fi

  # Not all tools are included in the bootstrap tools. Don’t link them if they don’t exist.
  if [ -e "$llvmPath/$llvmTool" ]; then
    ln -s "$llvmPath/$llvmTool" "$out/bin/$cctoolsTool"
  fi
@space@@space@
done

for tool in codesign_allocate gprof ranlib lipo install_name_tool; do
  toolsrc="@tools@/bin/$tool"
  if [ -e "$toolsrc" ]; then
    ln -s "@tools@/bin/$tool" "$out/bin/$tool"
  fi
@space@@space@
done

# Use the clang-integrated assembler. `as` in cctools is deprecated upstream and no longer built in nixpkgs.
makeWrapper "@clang@/bin/clang" "$out/bin/as" \
  --add-flags "-x assembler -integrated-as -c"

ln -s '@tools@/bin/ld' "$out/bin/ld"
