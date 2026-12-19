substituteInPlace cmake/modules/AddLLVM.cmake \
  --replace-fail 'set(_install_name_dir INSTALL_NAME_DIR "@rpath")' "set(_install_name_dir)"
rm test/MC/ELF/cfi-version.ll

substituteInPlace unittests/TargetParser/Host.cpp \
  --replace-fail '/usr/bin/sw_vers' "@darwinTools@/bin/sw_vers"
substituteInPlace test/ExecutionEngine/Interpreter/intrinsics.ll \
  --replace-fail "%roundeven32 = call float @llvm.roundeven.f32(float 0.000000e+00)" "" \
  --replace-fail "%roundeven64 = call double @llvm.roundeven.f64(double 0.000000e+00)" ""
substituteInPlace unittests/Support/VirtualFileSystemTest.cpp \
  --replace-fail "PhysicalFileSystemWorkingDirFailure" "DISABLED_PhysicalFileSystemWorkingDirFailure"
substituteInPlace unittests/Support/CMakeLists.txt \
  --replace-fail "Path.cpp" ""
rm unittests/Support/Path.cpp
substituteInPlace unittests/IR/CMakeLists.txt \
  --replace-fail "PassBuilderCallbacksTest.cpp" ""
rm unittests/IR/PassBuilderCallbacksTest.cpp
rm test/tools/llvm-objcopy/ELF/mirror-permissions-unix.test
rm test/tools/llvm-objcopy/ELF/strip-preserve-atime.test
patchShebangs test/BugPoint/compile-custom.ll.py
