substituteInPlace configure.ac \
  --replace-fail LIBTOOL=glibtool 'LIBTOOL=@libtool@/bin/libtool'

# Remove impurities
substituteInPlace libxo/Makefile.am \
  --replace-fail '-L/opt/local/lib' ""
