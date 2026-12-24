module

/-! Exclusive-create file entry point. Open and close follow Sys.File.Session.
The host calls and the adapter are trusted. -/
namespace Sys.Target.MLIR.CLI.Runtime

public def files := r#"
  llvm.func @fopen(!llvm.ptr, !llvm.ptr) -> !llvm.ptr
  llvm.func @fileno(!llvm.ptr) -> i32
  llvm.func @fclose(!llvm.ptr) -> i32
  llvm.mlir.global internal constant @input_mode("rb\00") : !llvm.array<3 x i8>
  llvm.mlir.global internal constant @create_mode("wbx\00") : !llvm.array<4 x i8>

  func.func @main(%argc: i32, %argv: !llvm.ptr) -> i32 {
    %three = arith.constant 3 : i32
    %valid = arith.cmpi eq, %argc, %three : i32
    cf.cond_br %valid, ^open, ^invalid
  ^invalid:
    func.call @reject() : () -> ()
    llvm.unreachable
  ^open:
    %zero = arith.constant 0 : i32
    %one = arith.constant 1 : index
    %two = arith.constant 2 : index
    %null = llvm.mlir.zero : !llvm.ptr
    %src = func.call @arg(%argv, %one) : (!llvm.ptr, index) -> !llvm.ptr
    %rb = llvm.mlir.addressof @input_mode : !llvm.ptr
    %input = llvm.call @fopen(%src, %rb) : (!llvm.ptr, !llvm.ptr) -> !llvm.ptr
    %missing = llvm.icmp "eq" %input, %null : !llvm.ptr
    cf.cond_br %missing, ^fail, ^create
  ^create:
    %dst = func.call @arg(%argv, %two) : (!llvm.ptr, index) -> !llvm.ptr
    %wbx = llvm.mlir.addressof @create_mode : !llvm.ptr
    %output = llvm.call @fopen(%dst, %wbx) : (!llvm.ptr, !llvm.ptr) -> !llvm.ptr
    %denied = llvm.icmp "eq" %output, %null : !llvm.ptr
    cf.cond_br %denied, ^input_only, ^transfer
  ^input_only:
    %closed = llvm.call @fclose(%input) : (!llvm.ptr) -> i32
    cf.br ^fail
  ^transfer:
    %in_fd = llvm.call @fileno(%input) : (!llvm.ptr) -> i32
    %out_fd = llvm.call @fileno(%output) : (!llvm.ptr) -> i32
    %in_ok = arith.cmpi sge, %in_fd, %zero : i32
    %out_ok = arith.cmpi sge, %out_fd, %zero : i32
    %ready = arith.andi %in_ok, %out_ok : i1
    %sent = scf.if %ready -> i1 {
      %no_arg = arith.constant false
      %status = func.call @sys_pump(%in_fd, %out_fd, %no_arg, %argv) : (i32, i32, i1, !llvm.ptr) -> i32
      %ok = arith.cmpi eq, %status, %zero : i32
      scf.yield %ok : i1
    } else {
      scf.yield %ready : i1
    }
    %finish = llvm.call @fclose(%output) : (!llvm.ptr) -> i32
    %release = llvm.call @fclose(%input) : (!llvm.ptr) -> i32
    %written = arith.cmpi eq, %finish, %zero : i32
    %released = arith.cmpi eq, %release, %zero : i32
    %complete = arith.andi %sent, %written : i1
    %success = arith.andi %complete, %released : i1
    cf.cond_br %success, ^done, ^fail
  ^done:
    return %zero : i32
  ^fail:
    %one32 = arith.constant 1 : i32
    return %one32 : i32
  }
"#

end Sys.Target.MLIR.CLI.Runtime
