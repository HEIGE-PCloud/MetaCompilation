# Replace hard-coded, impure system paths with the output path in the store.
sed -e "s|PATH=[^;]*|PATH='$out/bin'|" -i "pagesize/pagesize.sh"

# Requires BackgroundTaskManagement.framework headers.
sed -e '/    if (os_feature_enabled(cronBTMToggle, cronBTMCheck))/,/    }/d' -i atrun/atrun.c

# Fix format security errors
for src in latency/latency.c sc_usage/sc_usage.c; do
  substituteInPlace $src \
    --replace-fail 'printw(tbuf)' 'printw("%s", tbuf);'
done

# The libdispatch APIs it uses aren’t actually private. They’re available in the public headers.
substituteInPlace memory_pressure/memory_pressure.c \
  --replace-fail '<dispatch/private.h>' '<dispatch/dispatch.h>'
