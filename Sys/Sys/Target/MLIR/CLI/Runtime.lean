module

/-! Native POSIX adapters emitted alongside the certified algorithm.
Keep the literal MLIR in a Lean module so Lake tracks edits to the runtime. -/
namespace Sys.Target.MLIR.CLI.Runtime
public section

def common := r#"
  llvm.func @putchar(i32) -> i32
  llvm.func @exit(i32)
  llvm.func @write(i32, !llvm.ptr, i64) -> i64
  llvm.mlir.global internal constant @invalid("invalid input\0A") : !llvm.array<14 x i8>

  func.func private @reject() {
    %msg = llvm.mlir.addressof @invalid : !llvm.ptr
    %len = arith.constant 14 : i64
    %two = arith.constant 2 : i32
    %written = llvm.call @write(%two, %msg, %len) : (i32, !llvm.ptr, i64) -> i64
    llvm.call @exit(%two) : (i32) -> ()
    llvm.unreachable
  }

  func.func private @arg(%argv: !llvm.ptr, %i: index) -> !llvm.ptr {
    %idx = arith.index_cast %i : index to i64
    %slot = llvm.getelementptr %argv[%idx] : (!llvm.ptr, i64) -> !llvm.ptr, !llvm.ptr
    %str = llvm.load %slot : !llvm.ptr -> !llvm.ptr
    return %str : !llvm.ptr
  }

  // Print an unsigned word, most significant digit first. Depth is at most ten.
  func.func private @decimal(%x: i32) {
    %ten = arith.constant 10 : i32
    %zero = arith.constant 48 : i32
    %more = arith.cmpi uge, %x, %ten : i32
    scf.if %more {
      %prefix = arith.divui %x, %ten : i32
      func.call @decimal(%prefix) : (i32) -> ()
    }
    %digit = arith.remui %x, %ten : i32
    %ascii = arith.addi %digit, %zero : i32
    %out = llvm.call @putchar(%ascii) : (i32) -> i32
    return
  }

  func.func private @newline() {
    %lf = arith.constant 10 : i32
    %out = llvm.call @putchar(%lf) : (i32) -> i32
    return
  }
"#

def number := r#"
  // Each iteration starts with a value that fits in 32 bits, so the
  // multiply and add are exact in i64 even for rejected inputs.
  func.func private @number(%argv: !llvm.ptr, %i: index) -> i32 {
    %s = func.call @arg(%argv, %i) : (!llvm.ptr, index) -> !llvm.ptr
    %zero = arith.constant 0 : i64
    %ten = arith.constant 10 : i64
    %ascii0 = arith.constant 48 : i64
    %max = arith.constant 4294967295 : i64
    cf.br ^digit(%s, %zero : !llvm.ptr, i64)
  ^digit(%p: !llvm.ptr, %acc: i64):
    %ch = llvm.load %p : !llvm.ptr -> i8
    %c = arith.extui %ch : i8 to i64
    %d = arith.subi %c, %ascii0 : i64
    %valid = arith.cmpi ult, %d, %ten : i64
    %shift = arith.muli %acc, %ten : i64
    %value = arith.addi %shift, %d : i64
    %fits = arith.cmpi ule, %value, %max : i64
    %ok = arith.andi %valid, %fits : i1
    cf.cond_br %ok, ^advance, ^invalid
  ^advance:
    %next = llvm.getelementptr %p[1] : (!llvm.ptr) -> !llvm.ptr, i8
    %byte = llvm.load %next : !llvm.ptr -> i8
    %nul = arith.constant 0 : i8
    %end = arith.cmpi eq, %byte, %nul : i8
    cf.cond_br %end, ^done, ^digit(%next, %value : !llvm.ptr, i64)
  ^done:
    %word = arith.trunci %value : i64 to i32
    return %word : i32
  ^invalid:
    func.call @reject() : () -> ()
    llvm.unreachable
  }
"#

def buffer := r#"
  // Sizes come from argc or a byte count bounded by UINT32_MAX.
  func.func private @words(%n: index) -> memref<?xi32> {
    %buf = memref.alloc(%n) : memref<?xi32>
    %ptr = memref.extract_aligned_pointer_as_index %buf : memref<?xi32> -> index
    %zero = arith.constant 0 : index
    %null = arith.cmpi eq, %ptr, %zero : index
    %nonempty = arith.cmpi ne, %n, %zero : index
    %failed = arith.andi %null, %nonempty : i1
    scf.if %failed {
      %one = arith.constant 1 : i32
      llvm.call @exit(%one) : (i32) -> ()
    }
    return %buf : memref<?xi32>
  }
"#

def pair := r#"
  func.func @main(%argc: i32, %argv: !llvm.ptr) -> i32 {
    %three = arith.constant 3 : i32
    %ok = arith.cmpi eq, %argc, %three : i32
    cf.cond_br %ok, ^run, ^invalid
  ^invalid:
    func.call @reject() : () -> ()
    llvm.unreachable
  ^run:
    %one = arith.constant 1 : index
    %two = arith.constant 2 : index
    %x = func.call @number(%argv, %one) : (!llvm.ptr, index) -> i32
    %y = func.call @number(%argv, %two) : (!llvm.ptr, index) -> i32
    %result = func.call @sys_pair(%x, %y) : (i32, i32) -> i32
    func.call @decimal(%result) : (i32) -> ()
    func.call @newline() : () -> ()
    %zero = arith.constant 0 : i32
    return %zero : i32
  }
"#

def inplace := r#"
  func.func @main(%argc: i32, %argv: !llvm.ptr) -> i32 {
    %z = arith.constant 0 : index
    %one = arith.constant 1 : index
    %count = arith.index_castui %argc : i32 to index
    %args = arith.maxui %count, %one : index
    %n = arith.subi %args, %one : index
    %buf = func.call @words(%n) : (index) -> memref<?xi32>
    scf.for %i = %z to %n step %one {
      %j = arith.addi %i, %one : index
      %x = func.call @number(%argv, %j) : (!llvm.ptr, index) -> i32
      memref.store %x, %buf[%i] : memref<?xi32>
    }
    func.call @sys_inplace(%buf) : (memref<?xi32>) -> ()
    scf.for %i = %z to %n step %one {
      %sep = arith.cmpi ne, %i, %z : index
      scf.if %sep {
        %space = arith.constant 32 : i32
        %out = llvm.call @putchar(%space) : (i32) -> i32
      }
      %x = memref.load %buf[%i] : memref<?xi32>
      func.call @decimal(%x) : (i32) -> ()
    }
    memref.dealloc %buf : memref<?xi32>
    func.call @newline() : () -> ()
    %zero = arith.constant 0 : i32
    return %zero : i32
  }
"#

private def readBytes := r#"
  llvm.func @strlen(!llvm.ptr) -> i64
  llvm.func @read(i32, !llvm.ptr, i64) -> i64
  llvm.func @realloc(!llvm.ptr, i64) -> !llvm.ptr
  llvm.func @free(!llvm.ptr)

  // Read bytes, including embedded NULs. The largest capacity is 2^32,
  // one more byte than a Sys slice can hold, to distinguish overflow from EOF.
  func.func private @stdin_bytes() -> (!llvm.ptr, i64) {
    %fd = arith.constant 0 : i32
    %zero = arith.constant 0 : i64
    %start = arith.constant 4096 : i64
    %limit = arith.constant 4294967296 : i64
    %chunk = arith.constant 1048576 : i64
    %null = llvm.mlir.zero : !llvm.ptr
    cf.br ^grow(%null, %zero, %start : !llvm.ptr, i64, i64)
  ^grow(%old: !llvm.ptr, %size: i64, %cap: i64):
    %new = llvm.call @realloc(%old, %cap) : (!llvm.ptr, i64) -> !llvm.ptr
    %failed = llvm.icmp "eq" %new, %null : !llvm.ptr
    cf.cond_br %failed, ^error, ^read(%new, %size, %cap : !llvm.ptr, i64, i64)
  ^read(%buf: !llvm.ptr, %n: i64, %capacity: i64):
    %dst = llvm.getelementptr %buf[%n] : (!llvm.ptr, i64) -> !llvm.ptr, i8
    %room = arith.subi %capacity, %n : i64
    %request = arith.minui %room, %chunk : i64
    %got = llvm.call @read(%fd, %dst, %request) : (i32, !llvm.ptr, i64) -> i64
    %err = arith.cmpi slt, %got, %zero : i64
    cf.cond_br %err, ^error, ^check
  ^check:
    %eof = arith.cmpi eq, %got, %zero : i64
    cf.cond_br %eof, ^done, ^advance
  ^advance:
    %next = arith.addi %n, %got : i64
    %overflow = arith.cmpi uge, %next, %limit : i64
    cf.cond_br %overflow, ^invalid, ^more
  ^more:
    %full = arith.cmpi eq, %next, %capacity : i64
    %double = arith.addi %capacity, %capacity : i64
    cf.cond_br %full, ^grow(%buf, %next, %double : !llvm.ptr, i64, i64),
                      ^read(%buf, %next, %capacity : !llvm.ptr, i64, i64)
  ^done:
    return %buf, %n : !llvm.ptr, i64
  ^invalid:
    func.call @reject() : () -> ()
    llvm.unreachable
  ^error:
    %one = arith.constant 1 : i32
    llvm.call @exit(%one) : (i32) -> ()
    llvm.unreachable
  }

  func.func private @input_words(%argc: i32, %argv: !llvm.ptr) -> memref<?xi32> {
    %two = arith.constant 2 : i32
    %many = arith.cmpi ugt, %argc, %two : i32
    cf.cond_br %many, ^invalid, ^input
  ^input:
    %arg = arith.cmpi eq, %argc, %two : i32
    %one = arith.constant 1 : index
    %src, %len = scf.if %arg -> (!llvm.ptr, i64) {
      %str = func.call @arg(%argv, %one) : (!llvm.ptr, index) -> !llvm.ptr
      %bytes = llvm.call @strlen(%str) : (!llvm.ptr) -> i64
      scf.yield %str, %bytes : !llvm.ptr, i64
    } else {
      %data, %bytes = func.call @stdin_bytes() : () -> (!llvm.ptr, i64)
      scf.yield %data, %bytes : !llvm.ptr, i64
    }
    %max = arith.constant 4294967295 : i64
    %fits = arith.cmpi ule, %len, %max : i64
    cf.cond_br %fits, ^run, ^invalid
  ^invalid:
    func.call @reject() : () -> ()
    llvm.unreachable
  ^run:
    %z = arith.constant 0 : index
    %n = arith.index_cast %len : i64 to index
    %words = func.call @words(%n) : (index) -> memref<?xi32>
    scf.for %i = %z to %n step %one {
      %idx = arith.index_cast %i : index to i64
      %p = llvm.getelementptr %src[%idx] : (!llvm.ptr, i64) -> !llvm.ptr, i8
      %byte = llvm.load %p : !llvm.ptr -> i8
      %word = arith.extui %byte : i8 to i32
      memref.store %word, %words[%i] : memref<?xi32>
    }
    %stream = arith.cmpi ne, %argc, %two : i32
    scf.if %stream {
      llvm.call @free(%src) : (!llvm.ptr) -> ()
    }
    return %words : memref<?xi32>
  }
"#

def text := readBytes ++ r#"
  func.func @main(%argc: i32, %argv: !llvm.ptr) -> i32 {
    %words = func.call @input_words(%argc, %argv) : (i32, !llvm.ptr) -> memref<?xi32>
    %result = func.call @sys_text(%words) : (memref<?xi32>) -> i32
    memref.dealloc %words : memref<?xi32>
    func.call @decimal(%result) : (i32) -> ()
    func.call @newline() : () -> ()
    %zero = arith.constant 0 : i32
    return %zero : i32
  }
"#

def filter := readBytes ++ r#"
  llvm.func @fflush(!llvm.ptr) -> i32

  // Preserve binary data, including NUL. Report both immediate and
  // delayed errors from the buffered stdout stream.
  func.func @main(%argc: i32, %argv: !llvm.ptr) -> i32 {
    %words = func.call @input_words(%argc, %argv) : (i32, !llvm.ptr) -> memref<?xi32>
    func.call @sys_filter(%words) : (memref<?xi32>) -> ()
    %zero = arith.constant 0 : i32
    %one = arith.constant 1 : i32
    %mask = arith.constant 255 : i32
    %start = arith.constant 0 : index
    %step = arith.constant 1 : index
    %n = memref.dim %words, %start : memref<?xi32>
    cf.br ^check(%start : index)
  ^check(%i: index):
    %more = arith.cmpi ult, %i, %n : index
    cf.cond_br %more, ^emit, ^flush
  ^emit:
    %word = memref.load %words[%i] : memref<?xi32>
    %byte = arith.andi %word, %mask : i32
    %out = llvm.call @putchar(%byte) : (i32) -> i32
    %failed = arith.cmpi slt, %out, %zero : i32
    %next = arith.addi %i, %step : index
    cf.cond_br %failed, ^done(%one : i32), ^check(%next : index)
  ^flush:
    %null = llvm.mlir.zero : !llvm.ptr
    %rc = llvm.call @fflush(%null) : (!llvm.ptr) -> i32
    %ok = arith.cmpi eq, %rc, %zero : i32
    %status = arith.select %ok, %zero, %one : i32
    cf.br ^done(%status : i32)
  ^done(%result: i32):
    memref.dealloc %words : memref<?xi32>
    return %result : i32
  }
"#

end
end Sys.Target.MLIR.CLI.Runtime
