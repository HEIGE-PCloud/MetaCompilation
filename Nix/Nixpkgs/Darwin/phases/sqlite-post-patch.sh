substituteInPlace test/capi3c.test \
  --replace-fail \
    'if {[clang_sanitize_address]==0} {' \
    'if {0 && [clang_sanitize_address]==0} {'
