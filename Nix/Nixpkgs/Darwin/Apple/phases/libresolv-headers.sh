install -D -t "$out/include/mach-o" \
  '@dyld@/include/mach-o/dyld_priv.h'

substituteInPlace "$out/include/mach-o/dyld_priv.h" \
  --replace-fail ', bridgeos(3.0)' ""

cat <<EOF > "$out/include/mach-o/dyld_version_defines.h"
#pragma once
const dyld_build_version_t dyld_2024_SU_E_os_versions = { 1 /* macOS */, 150400 };
EOF
