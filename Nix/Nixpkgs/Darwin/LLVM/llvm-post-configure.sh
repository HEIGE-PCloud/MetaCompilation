# $1: part, $2: expected
check_version() {
  part="${1^^}"
  part="$(cat include/llvm/Config/llvm-config.h  | grep "#define LLVM_VERSION_${part} " | cut -d' ' -f3)"

  if [[ "$part" != "$2" ]]; then
    echo >&2 \
      "mismatch in the $1 version! we have version @release_version@" \
      "and expected the $1 version to be '$2'; the source has '$part' instead"
    exit 3
  fi
}

check_version major @major@
check_version minor @minor@
check_version patch @patch@
