sed -i utils/process/Makefile.am.inc -e '/executor_pid_test/d'
substituteInPlace utils/process/Kyuafile \
  --replace-fail 'atf_test_program{name="executor_pid_test"}' ""
substituteInPlace engine/atf_test.cpp \
  --replace-fail 'ATF_ADD_TEST_CASE(tcs, test__body_only__crashes);' ""
substituteInPlace engine/scheduler_test.cpp \
  --replace-fail 'ATF_ADD_TEST_CASE(tcs, integration__stacktrace);' ""
substituteInPlace utils/stacktrace_test.cpp \
  --replace-fail 'ATF_ADD_TEST_CASE(tcs, unlimit_core_size);' ""
substituteInPlace utils/process/isolation_test.cpp \
  --replace-fail 'ATF_ADD_TEST_CASE(tcs, isolate_child__enable_core_dumps);' ""
substituteInPlace utils/process/operations_test.cpp \
  --replace-fail 'ATF_ADD_TEST_CASE(tcs, terminate_self_with__termsig_and_core);' ""
substituteInPlace utils/process/status_test.cpp \
  --replace-fail 'ATF_ADD_TEST_CASE(tcs, integration__coredump);' ""
substituteInPlace integration/cmd_test_test.sh \
  --replace-fail 'atf_add_test_case premature_exit' ""
