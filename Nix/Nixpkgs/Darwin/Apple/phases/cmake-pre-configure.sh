substituteInPlace Modules/Platform/UnixPaths.cmake \
  --subst-var-by libc_bin @libc@ \
  --subst-var-by libc_dev @libc@ \
  --subst-var-by libc_lib @libc@
# CC_FOR_BUILD and CXX_FOR_BUILD are used to bootstrap cmake
configureFlags=("--parallel=${NIX_BUILD_CORES:-1}" "CC=$CC_FOR_BUILD" "CXX=$CXX_FOR_BUILD" ${configureFlags[@]} ${cmakeFlags[@]})
