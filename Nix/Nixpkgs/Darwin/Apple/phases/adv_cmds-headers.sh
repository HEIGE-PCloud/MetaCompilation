install -D -m644 -t "$out/include" \
  '@libplatform@/private/_simple.h' \
  '@Libc@/nls/FreeBSD/msgcat.h'

install -D -m644 -t "$out/include/System/sys" \
  '@xnu@/bsd/sys/persona.h' \
  '@xnu@/bsd/sys/proc.h'

install -D -m644 -t "$out/include/sys" \
  '@xnu@/bsd/sys/proc_private.h'
