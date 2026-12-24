// Test-only replacements for the two allocator symbols produced by MLIR.
// A vector can have at most two live buffers, with the older freed first.
#include <stdint.h>
#include <stdlib.h>

static void *oldest, *newest;
static uint64_t sizes[34];
static unsigned allocated, released, failed;

static unsigned refuse, attempts;
static uint64_t requested;

void refuse_allocations(unsigned deny) {
    refuse = deny;
    attempts = 0;
}

int check_probe(uint64_t bytes, unsigned called, unsigned granted) {
    int ok = !failed && !oldest && !newest && attempts == called
          && (!called || requested == bytes) && allocated == granted && released == granted;
    allocated = released = refuse = attempts = 0;
    return ok;
}

void *checked_alloc(INDEX_T bytes) {
    attempts++;
    requested = bytes;
    if (refuse) return NULL;
    void *ptr = malloc(bytes ? bytes : 1);
    if (!ptr || newest || allocated >= 34) abort();
    sizes[allocated++] = bytes;
    if (oldest) newest = ptr;
    else oldest = ptr;
    return ptr;
}

void checked_free(void *ptr) {
    if (!ptr || ptr != oldest) {
        failed = 1;
        return;
    }
    free(ptr);
    oldest = newest;
    newest = NULL;
    released++;
}

int check_allocations(uint32_t length) {
    uint64_t capacity = 0;
    unsigned i = 0;
    if (failed || oldest || newest || allocated != released) return 0;
    for (;;) {
        if (i >= allocated || sizes[i++] != 4 * capacity) return 0;
        if (capacity >= length) break;
        capacity = capacity ? 2 * capacity : 1;
    }
    if (allocated != i) return 0;
    allocated = released = 0;
    return 1;
}

int check_arena(uint32_t length) {
    if (failed || oldest || newest || allocated != 1 || released != 1) return 0;
    if (sizes[0] != 4 * (2 * (uint64_t)length + 1)) return 0;
    allocated = released = 0;
    return 1;
}
