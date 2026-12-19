touch "$out/nix-support/libc-cflags"
touch "$out/nix-support/libc-ldflags"
echo "-B@libSystem@/lib/" >> $out/nix-support/libc-crt1-cflags
include "-idirafter" "@libSystem@/include" >> $out/nix-support/libc-cflags

echo "@libSystem@" > $out/nix-support/orig-libc
echo "@libSystem@" > $out/nix-support/orig-libc-dev
touch "$out/nix-support/libcxx-cxxflags"
touch "$out/nix-support/libcxx-ldflags"
include -cxx-isystem "@libcxx@/include/c++/v1" >> $out/nix-support/libcxx-cxxflags
echo "-stdlib=libc++" >> $out/nix-support/libcxx-ldflags
