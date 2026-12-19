patchShebangs 'test cases'
substituteInPlace \
  'test cases/native/8 external program shebang parsing/script.int.in' \
  'test cases/common/274 customtarget exe for test/generate.py' \
    --replace-fail /usr/bin/env @core@/bin/env
substituteInPlace run_project_tests.py \
  --replace-fail "multiprocessing.cpu_count()" "int(os.environ['NIX_BUILD_CORES'])"
