# needed for some packages, especially packages that backport functionality
# to 2.x from 3.x
for item in $out/lib/@libPrefix@/test/*; do
  if [[ "$item" != */test_support.py*
     && "$item" != */test/support
     && "$item" != */test/libregrtest
     && "$item" != */test/regrtest.py* ]]; then
    rm -rf "$item"
  else
    echo $item
  fi
done
touch $out/lib/@libPrefix@/test/__init__.py

# Determinism: Windows installers were not deterministic.
# We're also not interested in building Windows installers.
find "$out" -name 'wininst*.exe' | xargs -r rm -f

# Use Python3 as default python
ln -s "$out/bin/idle3" "$out/bin/idle"
ln -s "$out/bin/pydoc3" "$out/bin/pydoc"
ln -s "$out/bin/python3" "$out/bin/python"
ln -s "$out/bin/python3-config" "$out/bin/python-config"
ln -s "$out/lib/pkgconfig/python3.pc" "$out/lib/pkgconfig/python.pc"
ln -sL "$out/share/man/man1/python3.1.gz" "$out/share/man/man1/python.1.gz"

# Get rid of retained dependencies on -dev packages, and remove
# some $TMPDIR references to improve binary reproducibility.
# Note that the .pyc file of _sysconfigdata.py should be regenerated!
for i in $out/lib/@libPrefix@/_sysconfigdata*.py $out/lib/@libPrefix@/config-3.14*/Makefile; do
   sed -i $i -e "s|$TMPDIR|/no-such-path|g"
done

# Further get rid of references. https://github.com/NixOS/nixpkgs/issues/51668
find $out/lib/python*/config-* -type f -print -exec nuke-refs @keep-references@ '{}' +
find $out/lib -name '_sysconfigdata*.py*' -print -exec nuke-refs @keep-references@ '{}' +

# Make the sysconfigdata module accessible on PYTHONPATH
# This allows build Python to import host Python's sysconfigdata
mkdir -p "$out/@sitePackages@"
ln -s "$out/lib/@libPrefix@/"_sysconfigdata*.py "$out/@sitePackages@/"
# Get rid of retained dependencies on -dev packages, and remove from _sysconfig_vars*.json introduced with Python3.14
for i in $out/lib/@libPrefix@/_sysconfig_vars*.json; do
   sed -i $i -e "s|$TMPDIR|/no-such-path|g"
done
find $out/lib -name '_sysconfig_vars*.json*' -print -exec nuke-refs @keep-references@ '{}' +
ln -s "$out/lib/@libPrefix@/"_sysconfig_vars*.json "$out/@sitePackages@/"
# Determinism: deterministic bytecode
# First we delete all old bytecode.
find $out -type d -name __pycache__ -print0 | xargs -0 -I {} rm -rf "{}"
# Python 3.7 implements PEP 552, introducing support for deterministic bytecode.
# compileall uses the therein introduced checked-hash method by default when
# `SOURCE_DATE_EPOCH` is set.
# We exclude lib2to3 because that's Python 2 code which fails
# We build 3 levels of optimized bytecode. Note the default level, without optimizations,
# is not reproducible yet. https://bugs.python.org/issue29708
# Not creating bytecode will result in a large performance loss however, so we do build it.
find $out -name "*.py" | $out/bin/python -m compileall -q -f -x "lib2to3" -i -
find $out -name "*.py" | $out/bin/python -O  -m compileall -q -f -x "lib2to3" -i -
find $out -name "*.py" | $out/bin/python -OO -m compileall -q -f -x "lib2to3" -i -
# *strip* shebang from libpython gdb script - it should be dual-syntax and
# interpretable by whatever python the gdb in question is using, which may
# not even match the major version of this python. doing this after the
# bytecode compilations for the same reason - we don't want bytecode generated.
mkdir -p $out/share/gdb
sed '/^#!/d' Tools/gdb/libpython.py > $out/share/gdb/libpython.py

# Disable system-wide pip installation. See https://peps.python.org/pep-0668/.
cat <<'EXTERNALLY_MANAGED' > $out/lib/@libPrefix@/EXTERNALLY-MANAGED
[externally-managed]
Error=This command has been disabled as it tries to modify the immutable
 `@storeDir@` filesystem.

 To use Python with Nix and nixpkgs, have a look at the online documentation:
 <https://nixos.org/manual/nixpkgs/stable/#python>.
EXTERNALLY_MANAGED
