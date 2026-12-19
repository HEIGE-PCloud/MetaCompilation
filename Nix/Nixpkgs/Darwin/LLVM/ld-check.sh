runHook preInstallCheck

cd "$NIX_BUILD_TOP/$sourceRoot"

export NIX_CFLAGS_COMPILE+=" --ld-path=$out/bin/ld"
export NIX_CFLAGS_LINK+=" -L$SDKROOT/usr/lib"
meson setup build-install-check --buildtype=$mesonBuildType '-Db_lto=true' '-Dlibllvm_path=@llvm@'

cd build-install-check
ninja src/ld/ld "-j$NIX_BUILD_CORES"

# Confirm that ld found the LTO library and reports it.
if ./src/ld/ld -v 2>&1 | grep -q 'LTO support'; then
    echo "LTO: supported"
else
    echo "LTO: not supported" && exit 1
fi

runHook postInstallCheck
