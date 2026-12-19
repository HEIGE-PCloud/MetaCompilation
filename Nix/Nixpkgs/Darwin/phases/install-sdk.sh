runHook preInstall

mkdir -p "$sdkpath"

cp -rd . "$sdkpath/MacOSX14.4.sdk"
ln -s "MacOSX14.4.sdk" "$sdkpath/MacOSX14.sdk"
ln -s "MacOSX14.4.sdk" "$sdkpath/MacOSX.sdk"

# Swift adds these locations to its search paths. Avoid spurious warnings by making sure they exist.
mkdir -p "$platformPath/Developer/Library/Frameworks"
mkdir -p "$platformPath/Developer/Library/PrivateFrameworks"
mkdir -p "$platformPath/Developer/usr/lib"

runHook postInstall
