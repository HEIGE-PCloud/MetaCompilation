ln -s libtool "$out/bin/ranlib"
ln -s nm-classic.1 "${!outputMan}/share/man/man1/nm.1"
ln -s otool-classic.1 "${!outputMan}/share/man/man1/otool.1"
ln -s size-classic.1 "${!outputMan}/share/man/man1/size.1"

# Move GNU as to its own output to prevent it from being used accidentally.
moveToOutput bin/gas "$gas"
moveToOutput libexec "$gas"
for arch in arm i386 x86_64; do
  mv "$gas/libexec/as/$arch/as-$arch" "$gas/libexec/as/$arch/as"
done

# Move libtool to its own output to allow packages to add it without pulling in all of cctools
moveToOutput bin/libtool "$libtool"
ln -s "$libtool/bin/libtool" "$out/bin/libtool"
