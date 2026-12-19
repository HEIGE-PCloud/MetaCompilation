cmakeFlagsArray+=(
  "-DDARWIN_macosx_CACHED_SYSROOT=$SDKROOT"
  "-DDARWIN_macosx_OVERRIDE_SDK_VERSION=$(jq -r .Version "$SDKROOT/SDKSettings.json")"
)
