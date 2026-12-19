runHook preCheck
if grep -Pqe '@[a-zA-Z_][0-9A-Za-z_'\''-]*@' "$target"; then
  echo The following look like unsubstituted Nix identifiers that remain in "$target":
  grep -Poe '@[a-zA-Z_][0-9A-Za-z_'\''-]*@' "$target"
  echo Use the more precise '`substitute`' function if this check is in error.
  exit 1
fi
runHook postCheck
