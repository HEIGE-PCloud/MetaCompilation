#include <lean/lean.h>
#include <CommonCrypto/CommonDigest.h>
#include <sys/stat.h>

lean_obj_res mc_sha256(b_lean_obj_arg bytes) {
    lean_object *out = lean_alloc_sarray(1, CC_SHA256_DIGEST_LENGTH, CC_SHA256_DIGEST_LENGTH);
    CC_SHA256_CTX ctx;
    CC_SHA256_Init(&ctx);
    size_t size = lean_sarray_size(bytes);
    const uint8_t *p = lean_sarray_cptr(bytes);
    while (size) {
        CC_LONG n = size > UINT32_MAX ? UINT32_MAX : (CC_LONG)size;
        CC_SHA256_Update(&ctx, p, n);
        p += n;
        size -= n;
    }
    CC_SHA256_Final(lean_sarray_cptr(out), &ctx);
    return out;
}

// NAR encodes the owner's execute bit. Lean's file metadata omits permissions.
lean_obj_res mc_executable(b_lean_obj_arg path) {
    struct stat st;
    if (lstat(lean_string_cstr(path), &st) != 0 || !S_ISREG(st.st_mode))
        return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("expected a regular source file")));
    return lean_io_result_mk_ok(lean_box((st.st_mode & S_IXUSR) != 0));
}
