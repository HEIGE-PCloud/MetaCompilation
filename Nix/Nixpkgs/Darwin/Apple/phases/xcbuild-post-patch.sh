substituteInPlace Libraries/pbxbuild/Sources/Tool/TouchResolver.cpp \
  --replace-fail "/usr/bin/touch" "touch"
substituteInPlace Libraries/pbxbuild/Sources/Tool/MakeDirectoryResolver.cpp \
  --replace-fail "/bin/mkdir" "mkdir"
substituteInPlace Libraries/pbxbuild/Sources/Tool/SymlinkResolver.cpp \
  --replace-fail "/bin/ln" "ln"
substituteInPlace Libraries/pbxbuild/Sources/Tool/ScriptResolver.cpp \
  --replace-fail "/bin/sh" "sh"
# Apple Open Sourced LZFSE, but not libcompression, and it isn't
# part of an impure framework we can add
substituteInPlace Libraries/libcar/Sources/Rendition.cpp \
  --replace "#if HAVE_LIBCOMPRESSION" "#if 0"
