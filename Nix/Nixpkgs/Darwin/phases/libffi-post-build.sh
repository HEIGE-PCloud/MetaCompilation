$CC -Os -Wl,-allowable_client,! -Wl,-not_for_dyld_shared_cache -Wl,-no_compact_unwind  -Wl,-no_fixup_chains \
  src/aarch64/trampoline.S -dynamiclib -o libffi-trampolines.dylib \
  -Iinclude -Ibuild -Ibuild/include \
  -install_name "$out/lib/libffi-trampoline.dylib" -Wl,-compatibility_version,1 -Wl,-current_version,1
