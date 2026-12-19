# Check to make sure the main output and the static runtime dependencies
# don't depend on perl
if grep -r '@perl@' $out $etc; then
  echo "Found an erroneous dependency on perl ^^^" >&2
  exit 1
fi
# cleanup cmake helpers for now (for OpenSSL >= 3.3), only rely on pkg-config.
# pkg-config gets its paths fixed correctly
rm -rf $dev/lib/cmake
