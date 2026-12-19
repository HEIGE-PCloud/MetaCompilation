runHook preInstall

mkdir -p "$out/bin" "$out/libexec" "$out/share/availability"

cp -r availability.dsl templates "$out/share/availability/"

substitute availability "$out/libexec/availability" \
  --replace-fail '/usr/bin/env python3' '@python@/bin/python3.14' \
  --replace-fail 'f"{os.path.abspath(os.path.dirname(sys.argv[0]))}/' "\"$out/share/availability/"
chmod a+x "$out/libexec/availability"

substitute @xnu@/bsd/sys/make_symbol_aliasing.sh "$out/libexec/make_symbol_aliasing.sh" \
--replace-fail "\${SDKROOT}/\${DRIVERKITROOT}/usr/local/libexec/availability.pl" "$out/libexec/availability" \
  --replace-fail '--macosx' '--macosx --threshold $SDKROOT'
chmod a+x "$out/libexec/make_symbol_aliasing.sh"

cat <<SCRIPT > "$out/bin/gen-headers"
#!/usr/bin/env bash
set -eu

declare -a headers=(
  Availability.h
  AvailabilityInternal.h
  AvailabilityInternalLegacy.h
  AvailabilityInternalPrivate.h
  AvailabilityMacros.h
  AvailabilityVersions.h
  os/availability.h
)

dest=\$2
threshold=\$1

for header in "\${headers[@]}"; do
  header_src=\${header/\//_}
  mkdir -p "\$(dirname "\$dest/include/\$header")"
  "$out/libexec/availability" \\
    --threshold "\$threshold" \\
    --preprocess "$out/share/availability/templates/\$header_src" "\$dest/include/\$header"
done

"$out/libexec/make_symbol_aliasing.sh" \$threshold "\$dest/include/sys/_symbol_aliasing.h"

# Remove macros from newer SDKs because they can confuse some programs about the SDK version.
declare -a versionParts=(\${threshold//./ })
if [ "\${versionParts[0]}" == "10" ]; then
  sdkMajor=\${versionParts[1]}
  sdkMinor=\${versionParts[2]:-0}
  for minor in \$(seq \$(("\$sdkMinor" + 1)) 9); do
    @sed@/bin/sed \\
      -E "/VERSION_10_\${sdkMajor}_\$minor/,/#endif/c\\ */" \\
      -i "\$dest/include/AvailabilityMacros.h"
  done
  for major in \$(seq \$(("\$sdkMajor" + 1)) 15); do
    @sed@/bin/sed \\
      -E "/VERSION_10_\$major/,/#endif/c\\ */" \\
      -i "\$dest/include/AvailabilityMacros.h"
  done
fi

SCRIPT
chmod a+x "$out/bin/gen-headers"

patchShebangs "$out/bin"

runHook postInstall
