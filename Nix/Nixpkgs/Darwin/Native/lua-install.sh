mkdir -p "$out/nix-support" "$out/share/doc/lua" "$out/lib/pkgconfig"
cp @utils@ $out/nix-support/utils.sh
mv "doc/"*.{gif,png,css,html} "$out/share/doc/lua/"
rmdir $out/{share,lib}/lua/@series@ $out/{share,lib}/lua
mkdir -p "$out/lib/pkgconfig"

cat >"$out/lib/pkgconfig/lua.pc" <<EOF
prefix=$out
libdir=$out/lib
includedir=$out/include
INSTALL_BIN=$out/bin
INSTALL_INC=$out/include
INSTALL_LIB=$out/lib
INSTALL_MAN=$out/man/man1

Name: Lua
Description: An Extensible Extension Language
Version: @version@
Requires:
Libs: -L$out/lib -llua
Cflags: -I$out/include
EOF
ln -s "$out/lib/pkgconfig/lua.pc" "$out/lib/pkgconfig/lua-@series@.pc"
ln -s "$out/lib/pkgconfig/lua.pc" "$out/lib/pkgconfig/lua@series@.pc"
ln -s "$out/lib/pkgconfig/lua.pc" "$out/lib/pkgconfig/lua@short@.pc"

# Make documentation outputs of different versions co-installable.
mv $out/share/doc/lua $out/share/doc/lua-@version@
