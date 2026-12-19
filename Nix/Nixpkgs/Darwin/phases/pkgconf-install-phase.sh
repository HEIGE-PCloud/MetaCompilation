runHook preInstall
install -Dm644 pkg.m4 $out/share/aclocal/pkg.m4
install -Dm755 pkgconf-lite $out/bin/pkgconf
ln -s pkgconf $out/bin/pkg-config
runHook postInstall
