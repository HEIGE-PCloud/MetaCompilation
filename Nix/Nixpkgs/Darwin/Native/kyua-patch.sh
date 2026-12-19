# Fix a linking error on Darwin. Embedding an archive in an archive isn’t portable.
substituteInPlace cli/Makefile.am.inc \
  --replace-fail 'libcli_a_LIBADD = libutils.a' "" \
  --replace-fail 'CLI_LIBS = ' 'CLI_LIBS = libutils.a '
