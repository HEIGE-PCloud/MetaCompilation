# Copy dyldinfo source files
cp @dyldinfo@/doc/man/man1/dyldinfo.1 doc/man/man1/dyldinfo.1
cp @dyldinfo@/src/other/dyldinfo.cpp src/other/dyldinfo.cpp

# Copy machochecker source files
cp @machochecker@/src/other/machochecker.cpp src/other/machochecker.cpp

# The current version of cctools in Nixpkgs needs libprunetrie
cp @machochecker@/src/other/PruneTrie.cpp src/other/PruneTrie.cpp
cp @machochecker@/src/other/prune_trie.h src/other/prune_trie.h

# Copy files needed from libtapi by ld64
mkdir -p subprojects/libtapi/tapi
cp @tapi@/tools/libtapi/*.cpp subprojects/libtapi
cp @tapi@/LICENSE.TXT subprojects/libtapi/LICENSE.TXT

declare -a tapiHeaders=(
  APIVersion.h
  Defines.h
  LinkerInterfaceFile.h
  PackedVersion32.h
  Symbol.h
  Version.h
  Version.inc.in
  tapi.h
)
for header in "${tapiHeaders[@]}"; do
  cp @tapi@/include/tapi/$header subprojects/libtapi/tapi/$header
done
