/* main.c
   Single-file C program that:
   - reads input.json from current directory
   - extracts numeric-keyed objects (like "1", "2", ...)
   - for each object reads "base" and "value"
   - converts value (in the given base) to a big integer
   - sorts entries by numeric key and multiplies the first k values (keys.k)
   - prints the decimal product
*/

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <ctype.h>
#include <stdint.h>

#define BLOCK_BASE 1000000000LL  /* 1e9 per limb */

/* ---------- Big integer (non-negative) ---------- */
typedef struct {
    int len;
    int cap;
    int64_t *d; /* limbs, little-endian: d[0] = least-significant */
} BigInt;

static BigInt* bi_new() {
    BigInt *b = malloc(sizeof(BigInt));
    b->cap = 8;
    b->len = 1;
    b->d = calloc(b->cap, sizeof(int64_t));
    b->d[0] = 0;
    return b;
}
static void bi_free(BigInt *b) { if (!b) return; free(b->d); free(b); }
static void bi_ensure(BigInt *b, int need) {
    if (need <= b->cap) return;
    int old = b->cap;
    while (b->cap < need) b->cap <<= 1;
    b->d = realloc(b->d, b->cap * sizeof(int64_t));
    for (int i = old; i < b->cap; ++i) b->d[i] = 0;
}
static void bi_trim(BigInt *b) {
    while (b->len > 1 && b->d[b->len - 1] == 0) b->len--;
}

/* multiply by small (int) */
static void bi_mul_small(BigInt *b, int m) {
    if (m == 0) {
        b->len = 1; b->d[0] = 0;
        return;
    }
    __int128 carry = 0;
    for (int i = 0; i < b->len; ++i) {
        __int128 prod = (__int128)b->d[i] * m + carry;
        b->d[i] = (int64_t)(prod % BLOCK_BASE);
        carry = prod / BLOCK_BASE;
    }
    while (carry) {
        bi_ensure(b, b->len + 1);
        b->d[b->len++] = (int64_t)(carry % BLOCK_BASE);
        carry /= BLOCK_BASE;
    }
}

/* add small (int) */
static void bi_add_small(BigInt *b, int v) {
    __int128 carry = v;
    int i = 0;
    while (carry) {
        if (i >= b->len) {
            bi_ensure(b, i + 1);
            b->d[b->len++] = 0;
        }
        __int128 s = (__int128)b->d[i] + carry;
        b->d[i] = (int64_t)(s % BLOCK_BASE);
        carry = s / BLOCK_BASE;
        i++;
    }
}

/* multiply two bigints (returns new BigInt). O(n*m) */
static BigInt* bi_mul(const BigInt *a, const BigInt *b) {
    BigInt *r = bi_new();
    int rlen = a->len + b->len;
    bi_ensure(r, rlen);
    for (int i = 0; i < rlen; ++i) r->d[i] = 0;
    for (int i = 0; i < a->len; ++i) {
        __int128 carry = 0;
        for (int j = 0; j < b->len; ++j) {
            int idx = i + j;
            __int128 cur = (__int128)r->d[idx] + (__int128)a->d[i] * b->d[j] + carry;
            r->d[idx] = (int64_t)(cur % BLOCK_BASE);
            carry = cur / BLOCK_BASE;
        }
        int idx = i + b->len;
        while (carry) {
            __int128 cur = (__int128)r->d[idx] + carry;
            r->d[idx] = (int64_t)(cur % BLOCK_BASE);
            carry = cur / BLOCK_BASE;
            idx++;
        }
    }
    r->len = rlen;
    bi_trim(r);
    return r;
}

/* convert to decimal string (caller frees) */
static char* bi_to_string(const BigInt *b) {
    /* rough estimate digits = len * 9 + 5 */
    int approx = b->len * 9 + 10;
    char *buf = malloc(approx);
    /* print highest limb without leading zeros */
    int pos = 0;
    pos += sprintf(buf + pos, "%lld", (long long)b->d[b->len - 1]);
    for (int i = b->len - 2; i >= 0; --i) {
        pos += sprintf(buf + pos, "%09lld", (long long)b->d[i]);
    }
    buf[pos] = '\0';
    return buf;
}

/* ---------- file reading ---------- */
static char* read_file_to_string(const char *path) {
    FILE *f = fopen(path, "rb");
    if (!f) return NULL;
    fseek(f, 0, SEEK_END);
    long sz = ftell(f);
    fseek(f, 0, SEEK_SET);
    char *s = malloc(sz + 1);
    if (!s) { fclose(f); return NULL; }
    size_t r = fread(s, 1, sz, f);
    s[r] = '\0';
    fclose(f);
    return s;
}

/* ---------- JSON-ish extraction (simple, tolerant) ---------- */
typedef struct {
    int keynum;      /* numeric key */
    char *basestr;   /* string form of base, e.g. "10" */
    char *valstr;    /* digits string */
} Entry;

static char* substr_dup(const char *s, int len) {
    char *t = malloc(len + 1);
    memcpy(t, s, len);
    t[len] = '\0';
    return t;
}

/* find number k inside "keys" object (keys.k). returns -1 if not found */
static int parse_keys_k(const char *s) {
    const char *p = strstr(s, "\"keys\"");
    if (!p) return -1;
    const char *pk = strstr(p, "\"k\"");
    if (!pk) return -1;
    const char *c = pk;
    while (*c && *c != ':') c++;
    if (!*c) return -1;
    c++;
    while (*c && !isdigit((unsigned char)*c) && *c != '-') c++;
    if (!*c) return -1;
    return atoi(c);
}

/* parse numeric-key entries and extract base/value pairs */
static Entry* parse_entries(const char *s, int *out_count) {
    Entry *arr = NULL;
    int cnt = 0, cap = 0;
    const char *p = s;
    while (1) {
        /* find next quote */
        p = strchr(p, '"');
        if (!p) break;
        const char *q = p + 1;
        /* must be digits for a numeric key */
        const char *r = q;
        if (!isdigit((unsigned char)*r)) { p = q; continue; }
        while (isdigit((unsigned char)*r)) r++;
        if (*r != '"') { p = r; continue; } /* not a numeric key */
        /* numeric key found between q..(r-1) */
        int keynum = (int)strtol(q, NULL, 10);
        /* ensure ':' follows */
        const char *after = r + 1;
        while (*after && isspace((unsigned char)*after)) after++;
        if (*after != ':') { p = r; continue; }
        /* now find the object opening '{' */
        const char *obj = strchr(after, '{');
        if (!obj) { p = r; continue; }

        /* Attempt to find "base" and "value" inside this object (search from obj) */
        const char *base_pos = strstr(obj, "\"base\"");
        const char *value_pos = strstr(obj, "\"value\"");
        if (!base_pos || !value_pos) { p = r; continue; }
        /* Make sure base_pos and value_pos are before the closing '}' of this object (approx).
           We'll find the next '}' after obj and ensure base/value are before it. */
        const char *obj_end = strchr(obj, '}');
        if (!obj_end) { p = r; continue; }
        if (!(base_pos < obj_end && value_pos < obj_end)) { p = r; continue; }

        /* extract base string */
        const char *colonb = strchr(base_pos, ':');
        if (!colonb || colonb > obj_end) { p = r; continue; }
        const char *bq = strchr(colonb, '"');
        if (!bq || bq > obj_end) { p = r; continue; }
        const char *bqe = strchr(bq + 1, '"');
        if (!bqe || bqe > obj_end) { p = r; continue; }
        char *basestr = substr_dup(bq + 1, (int)(bqe - (bq + 1)));

        /* extract value string */
        const char *colonv = strchr(value_pos, ':');
        if (!colonv || colonv > obj_end) { free(basestr); p = r; continue; }
        const char *vq = strchr(colonv, '"');
        if (!vq || vq > obj_end) { free(basestr); p = r; continue; }
        const char *vqe = strchr(vq + 1, '"');
        if (!vqe || vqe > obj_end) { free(basestr); p = r; continue; }
        char *valstr = substr_dup(vq + 1, (int)(vqe - (vq + 1)));

        /* push */
        if (cnt + 1 > cap) {
            cap = cap ? cap * 2 : 8;
            arr = realloc(arr, cap * sizeof(Entry));
        }
        arr[cnt].keynum = keynum;
        arr[cnt].basestr = basestr;
        arr[cnt].valstr = valstr;
        cnt++;

        p = r;
    }
    *out_count = cnt;
    return arr;
}

/* convert a digit char to its integer value, returns -1 for invalid */
static int ch_digit_val(char c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'z') return 10 + (c - 'a');
    if (c >= 'A' && c <= 'Z') return 10 + (c - 'A');
    return -1;
}

/* convert value string in base 'b' into BigInt (new object returned) */
static BigInt* convert_str_to_bigint(const char *val, int base) {
    BigInt *res = bi_new();
    for (const char *p = val; *p; ++p) {
        if (isspace((unsigned char)*p)) continue;
        int dv = ch_digit_val(*p);
        if (dv < 0) continue;
        /* assume input digits valid for given base, but if dv >= base, still process (best-effort) */
        bi_mul_small(res, base);
        bi_add_small(res, dv);
    }
    return res;
}

/* numeric sort of entries by key */
static int entry_cmp(const void *A, const void *B) {
    const Entry *a = A, *b = B;
    return (a->keynum < b->keynum) ? -1 : (a->keynum > b->keynum) ? 1 : 0;
}

/* ---------- main ---------- */
int main(void) {
    char *json = read_file_to_string("input.json");
    if (!json) {
        fprintf(stderr, "Could not open input.json in current directory.\n");
        return 1;
    }

    int k = parse_keys_k(json);
    if (k <= 0) {
        /* default: if no k present, use all entries */
        k = -1; /* marker */
    }

    int nentries = 0;
    Entry *entries = parse_entries(json, &nentries);
    if (!entries || nentries == 0) {
        fprintf(stderr, "No numeric entries with base/value found in input.json\n");
        free(json);
        return 1;
    }

    /* sort by key number */
    qsort(entries, nentries, sizeof(Entry), entry_cmp);

    if (k == -1) k = nentries;
    if (k > nentries) k = nentries;

    /* multiply first k entries */
    BigInt *product = bi_new();
    /* set product = 1 */
    product->d[0] = 1;
    product->len = 1;

    for (int i = 0; i < k; ++i) {
        int base = atoi(entries[i].basestr);
        if (base < 2) base = 10; /* fallback */
        BigInt *num = convert_str_to_bigint(entries[i].valstr, base);
        BigInt *tmp = bi_mul(product, num);
        bi_free(product);
        bi_free(num);
        product = tmp;
    }

    char *out = bi_to_string(product);
    printf("%s\n", out);

    /* cleanup */
    free(out);
    bi_free(product);
    for (int i = 0; i < nentries; ++i) {
        free(entries[i].basestr);
        free(entries[i].valstr);
    }
    free(entries);
    free(json);
    return 0;
}
