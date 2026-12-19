mkdir -p "$out/include/sys"
'@availability@/bin/gen-headers' @sdkVersion@ "$out"

install -D -t "$out/include/CFOpenDirectory" \
  '@OpenDirectory@/Core/CFOpenDirectoryPriv.h' \
  '@OpenDirectory@/Core/CFODTrigger.h'
touch "$out/include/CFOpenDirectory/CFOpenDirectoryConstantsPriv.h"

install -D -t "$out/include/IOKit" \
  '@xnu@/iokit/IOKit/IOKitKeysPrivate.h'

install -D -t "$out/include/OpenDirectory" \
  '@OpenDirectory@/Framework/OpenDirectoryPriv.h' \
  '@OpenDirectory@/Framework/NSOpenDirectoryPriv.h'

install -D -t "$out/include/System/sys" \
  '@xnu@/bsd/sys/proc.h' \
  '@xnu@/bsd/sys/proc_uuid_policy.h'

install -D -t "$out/include" \
  '@libmalloc@/private/stack_logging.h' \
  '@libplatform@/private/_simple.h' \
  '@xnu@/libsyscall/wrappers/libproc/libproc_private.h' \
  '@xnu@/libsyscall/wrappers/spawn/spawn_private.h'
touch "$out/include/btm.h"

install -D -t "$out/include/System/i386" \
  '@xnu@/osfmk/i386/cpu_capabilities.h'

install -D -t "$out/include/kern" \
  '@xnu@/osfmk/kern/debug.h'

install -D -t "$out/include/mach" \
  '@xnu@/osfmk/mach/coalition.h'

install -D -t "$out/include/os" \
  '@Libc@/os/assumes.h' \
  '@Libc@/os/variant_private.h' \
  '@xnu@/libkern/os/base_private.h'
substituteInPlace "$out/include/os/variant_private.h" \
  --replace-fail ', bridgeos(4.0)' "" \
  --replace-fail ', bridgeos' ""
touch "$out/include/os/feature_private.h"

install -D -t "$out/include/sys" \
  '@xnu@/bsd/sys/csr.h' \
  '@xnu@/bsd/sys/event_private.h' \
  '@xnu@/bsd/sys/kdebug_private.h' \
  '@xnu@/bsd/sys/kern_memorystatus.h' \
  '@xnu@/bsd/sys/pgo.h' \
  '@xnu@/bsd/sys/proc_info_private.h' \
  '@xnu@/bsd/sys/proc_private.h' \
  '@xnu@/bsd/sys/reason.h' \
  '@xnu@/bsd/sys/resource.h' \
  '@xnu@/bsd/sys/resource_private.h' \
  '@xnu@/bsd/sys/spawn_internal.h' \
  '@xnu@/bsd/sys/stackshot.h'

cat <<EOF > "$out/include/sys/kdebug.h"
#pragma once
#include_next <sys/kdebug.h>
#include <sys/kdebug_private.h>
EOF

cat <<EOF > "$out/include/sys/proc_info.h"
#pragma once
#include_next <sys/proc_info.h>
#include <sys/proc_info_private.h>
EOF

# Older source releases depend on CrashReporterClient.h, but it’s not publicly available.
touch "$out/include/CrashReporterClient.h"
