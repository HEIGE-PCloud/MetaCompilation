cat > config.over <<EOF

myuname="nixpkgs"
myhostname="nixpkgs"
cf_by="nixpkgs"
cf_time="$(date -d "@$SOURCE_DATE_EPOCH")"
EOF

# Compress::Raw::Zlib should use our zlib package instead of the one
# included with the distribution
cat > ./cpan/Compress-Raw-Zlib/config.in <<EOF
BUILD_ZLIB   = False
ZLIB_INCLUDE = @zlibDev@/include
ZLIB_LIB     = @zlib@/lib
OLD_ZLIB     = False
GZIP_OS_CODE = AUTO_DETECT
USE_ZLIB_NG  = False
EOF
substituteInPlace hints/darwin.sh --replace "env MACOSX_DEPLOYMENT_TARGET=10.3" ""
