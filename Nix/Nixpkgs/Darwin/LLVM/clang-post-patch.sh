# Make sure clang passes the correct location of libLTO to ld64
substituteInPlace lib/Driver/ToolChains/Darwin.cpp \
  --replace-fail 'StringRef P = llvm::sys::path::parent_path(D.Dir);' 'StringRef P = "@llvm@";'
(cd tools && ln -s ../../clang-tools-extra extra)
