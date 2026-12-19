unpackFile '@xnu@'

# Verify that the Xcode project has not changed unexpectedly.
hashType=$(echo $xcodeHash | cut -d- -f1)
expectedHash=$(echo $xcodeHash | cut -d- -f2)
hash=$(openssl "$hashType" -binary "$sourceRoot/cctools.xcodeproj/project.pbxproj" | base64)

if [ "$hash" != "$expectedHash" ]; then
  echo 'error: hash mismatch in cctools.xcodeproj/project.pbxproj'
  echo "        specified: $xcodeHash"
  echo "           got:    $hashType-$hash"
  echo
  echo 'Upstream Xcode project has changed. Update `meson.build` with any changes, then update `xcodeHash`.'
  echo 'Use `nix-hash --flat --sri --type sha256 cctools.xcodeproj/project.pbxproj` to regenerate it.'
  exit 1
fi
