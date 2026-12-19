# If we're building dynamic libraries, then don't install static
# libraries.
if [ -n "$(echo $out/lib/*.so $out/lib/*.dylib $out/lib/*.dll)" ]; then
    rm "$out/lib/"*.a
fi

# 'etc' is a separate output on static builds only.
etc=$out
mkdir -p $bin
mv $out/bin $bin/bin

# c_rehash is a legacy perl script with the same functionality
# as `openssl rehash`
# this wrapper script is created to maintain backwards compatibility without
# depending on perl
makeWrapper $bin/bin/openssl $bin/bin/c_rehash \
  --add-flags "rehash"

mkdir $dev
mv $out/include $dev/

# remove dependency on Perl at runtime
rm -r $etc/etc/ssl/misc

rmdir $etc/etc/ssl/{certs,private}
