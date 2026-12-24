// The external symbol has a partial contract. Zero must never reach it.
#include <stdint.h>
#include <stdlib.h>

uint32_t sys_import_remainder(uint32_t x, uint32_t y) {
    if (!y) abort();
    return x % y;
}
