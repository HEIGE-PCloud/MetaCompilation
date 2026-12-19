substituteInPlace dist/PathTools/Cwd.pm \
  --replace "/bin/pwd" "$(type -P pwd)"
# Perl's build system uses the src variable, and its value may end up in
# the output in some cases (when cross-compiling).
unset src
