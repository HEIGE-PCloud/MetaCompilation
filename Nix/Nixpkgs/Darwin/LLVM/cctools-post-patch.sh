substitute @build@ meson.build \
  --subst-var version
cp @options@ meson.options

# Make sure as’s clang driver uses clang from nixpkgs and finds the drivers in the store.
substituteInPlace as/driver.c \
  --subst-var-by clang-unwrapped '@clang@' \
  --subst-var-by gas '@gas@'

# Need to set the path to make sure cctools can find ld64 in the store.
substituteInPlace libstuff/execute.c \
  --subst-var-by ld64_path '@ld@/bin/ld'

# Set the target prefix for `ranlib`
substituteInPlace misc/libtool.c \
  --subst-var-by targetPrefix ''

# Use libxar from nixpkgs
for cctool_src in misc/nm.c otool/print_bitcode.c; do
  substituteInPlace $cctool_src \
    --replace-fail 'makestr(prefix, "../lib/libxar.dylib", NULL)' '"@xar@/lib/libxar.dylib"' \
    --replace-fail '/usr/lib/libxar.dylib' '@xar@/lib/libxar.dylib'
done

# Use libLTO.dylib from nixpkgs LLVM
substituteInPlace libstuff/llvm.c \
  --replace-fail 'getenv("LIBLTO_PATH")' '"@llvm@/lib/libLTO.dylib"'

cp ../xnu-src/EXTERNAL_HEADERS/mach-o/fixup-chains.h include/mach-o/fixup-chains.h
