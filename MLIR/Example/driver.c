// Host I/O only. All computation lives in the compiled Sys entry point.
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

_Static_assert(sizeof(void *) == 8, "The examples target a 64-bit host.");

#ifndef SYS_TEXT
static uint32_t number(const char *s) {
    uint64_t x = 0;
    if (!*s) goto invalid;
    for (const char *p = s; *p; ++p) {
        if (*p < '0' || *p > '9') goto invalid;
        x = x * 10 + (unsigned)(*p - '0');
        if (x > UINT32_MAX) goto invalid;
    }
    return (uint32_t)x;
invalid:
    fprintf(stderr, "Expected an unsigned decimal integer from 0 to 4294967295, got '%s'\n", s);
    exit(2);
}
#endif

#ifdef SYS_PAIR
extern uint32_t sys_pair(uint32_t, uint32_t);
int main(int argc, char **argv) {
    if (argc != 3) {
        fprintf(stderr, "Usage: %s NUMBER NUMBER\n", argv[0]);
        return 2;
    }
    printf("%" PRIu32 "\n", sys_pair(number(argv[1]), number(argv[2])));
    return 0;
}
#else
// An identity-layout memref is (base, aligned, offset, length, stride).
#define DESC uint32_t *, uint32_t *, int64_t, int64_t, int64_t
#ifdef SYS_TEXT
extern uint32_t sys_text(DESC);
#else
extern void sys_inplace(DESC);
#endif

static uint32_t *resize(uint32_t *data, size_t n) {
    if (n > UINT32_MAX) {
        fputs("Input exceeds the Sys slice length limit.\n", stderr);
        exit(2);
    }
    uint32_t *p = realloc(data, (n ? n : 1) * sizeof(uint32_t));
    if (!p) {
        perror("realloc");
        exit(1);
    }
    return p;
}

int main(int argc, char **argv) {
#ifdef SYS_TEXT
    if (argc > 2) {
        fprintf(stderr, "Usage: %s [TEXT] or pipe text on standard input\n", argv[0]);
        return 2;
    }
    size_t n = 0, capacity = argc == 2 ? strlen(argv[1]) : 4096;
    uint32_t *data = resize(NULL, capacity);
    if (argc == 2) {
        for (; n < capacity; ++n) data[n] = (unsigned char)argv[1][n];
    } else {
        int ch;
        while ((ch = getchar()) != EOF) {
            if (n == capacity) {
                capacity = capacity > UINT32_MAX / 2 && capacity < UINT32_MAX
                    ? UINT32_MAX : capacity * 2;
                data = resize(data, capacity);
            }
            data[n++] = (uint32_t)ch;
        }
        if (ferror(stdin)) {
            perror("stdin");
            free(data);
            return 1;
        }
    }
    printf("%" PRIu32 "\n", sys_text(data, data, 0, n, 1));
#else
    size_t n = (size_t)argc - 1;
    uint32_t *data = resize(NULL, n);
    for (size_t i = 0; i < n; ++i) data[i] = number(argv[i + 1]);
    sys_inplace(data, data, 0, n, 1);
    for (size_t i = 0; i < n; ++i)
        printf("%s%" PRIu32, i ? " " : "", data[i]);
    putchar('\n');
#endif
    free(data);
    return 0;
}
#endif
