substituteInPlace configure \
  --replace-fail '/usr/bin/libtool' 'ar' \
  --replace-fail 'AR="libtool"' 'AR="ar"' \
  --replace-fail 'ARFLAGS="-o"' 'ARFLAGS="-r"'
substituteInPlace win32/zlib.def \
  --replace-fail 'gzopen_w' ""
substituteInPlace zlib.pc.in \
  --replace-fail 'Libs: -L${libdir} -L${sharedlibdir} -lz' 'Libs: -L${sharedlibdir} -lz'
