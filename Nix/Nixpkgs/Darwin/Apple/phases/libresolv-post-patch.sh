cp @Libc@/include/arpa/nameser_compat.h arpa/nameser_compat.h

# Use CommonCrypto’s implementation of MD5. The upstream build appears to use corecrypto, which we can’t use.
substituteInPlace hmac_link.c \
  --replace-fail '<md5.h>' '<CommonCrypto/CommonDigest.h>'
