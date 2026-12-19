export PKG_CONFIG_LIBDIR="$dev/lib/pkgconfig"
mkdir -p "$PKG_CONFIG_LIBDIR"
configureFlags+=(
  "--libdir=$out/lib"
  "--includedir=$dev/include"
  "--bindir=$dev/bin"
  "--mandir=$man/share/man"
  "--with-pkg-config-libdir=$PKG_CONFIG_LIBDIR"
)
