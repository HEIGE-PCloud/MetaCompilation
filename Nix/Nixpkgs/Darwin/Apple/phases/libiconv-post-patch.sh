# Work around unnecessary private API usage in libcharset.
mkdir -p libcharset/os && cat <<EOF > libcharset/os/variant_private.h
  #pragma once
  #include <stdbool.h>
  static inline bool os_variant_has_internal_content(const char*) { return false; }
EOF

# Add additional test cases found while working on packaging libiconv in nixpkgs.
cp @test@ tests/libiconv/nixpkgs_test.c
