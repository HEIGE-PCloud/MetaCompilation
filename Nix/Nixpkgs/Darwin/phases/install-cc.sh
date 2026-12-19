mkdir -p $out/bin $out/nix-support

wrap() {
  local dst="$1"
  local wrapper="$2"
  export prog="$3"
  export use_response_file_by_default=1
  substituteAll "$wrapper" "$out/bin/$dst"
  chmod +x "$out/bin/$dst"
}

include() {
  printf -- '%s %s\n' "$1" "$2"
  local scrubbed="$NIX_STORE/eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee-${2#"$NIX_STORE"/*-}"
printf -- '-fmacro-prefix-map=%s=%s\n' "$2" "$scrubbed"

}
echo $cc > $out/nix-support/orig-cc

ccPath="@clang@/bin"
for bbin in $bintools/bin/*; do
  mkdir -p "$out/bin"
  ln -s "$bbin" "$out/bin/$(basename $bbin)"
done
export named_cc=cc
export named_cxx=c++

if [ -e $ccPath/gcc ]; then
  wrap gcc $wrapper $ccPath/gcc
  ln -s gcc $out/bin/cc
  export named_cc=gcc
  export named_cxx=g++
elif [ -e $ccPath/clang ]; then
  wrap clang $wrapper $ccPath/clang
  ln -s clang $out/bin/cc
  export named_cc=clang
  export named_cxx=clang++
elif [ -e $ccPath/arocc ]; then
  wrap arocc $wrapper $ccPath/arocc
  ln -s arocc $out/bin/cc
  export named_cc=arocc
fi

if [ -e $ccPath/g++ ]; then
  wrap g++ $wrapper $ccPath/g++
  ln -s g++ $out/bin/c++
elif [ -e $ccPath/clang++ ]; then
  wrap clang++ $wrapper $ccPath/clang++
  ln -s clang++ $out/bin/c++
fi

if [ -e $ccPath/cpp ]; then
  wrap cpp $wrapper $ccPath/cpp
elif [ -e $ccPath/cpp ]; then
  wrap cpp $wrapper $ccPath/cpp
fi
