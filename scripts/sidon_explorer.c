/*
 * sidon_explorer.c — deterministic exact computation of h(N) = maxSidonSize N.
 *
 * Uses: h(N) ∈ {h(N-1), h(N-1)+1}, and a Sidon set of size h(N-1)+1 in [1,N] must contain
 * both 1 and N (otherwise a translate fits in [1,N-1]). Equivalently we search Golomb rulers
 * of length N-1 with k marks containing 0 and N-1. Depth-first search with a 128-bit
 * difference mask (supports N ≤ 128) plus the mirror-symmetry break (second mark < length -
 * second-to-last mark is not enforced; we only use the cheap bound below).
 *
 * Output (stdout), one line per N:  N h(N) witness(1-indexed, space separated)
 *
 * Build: cc -O2 -o sidon_explorer sidon_explorer.c
 * Run:   ./sidon_explorer NMAX
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef unsigned __int128 u128;

static int L;            /* ruler length = N-1 */
static int K;            /* target number of marks */
static int marks[64];
static int best[64];

/* Lower bound on the length of a Golomb ruler with r marks (r ≤ 12, known optimal values). */
static const int G[] = {0, 0, 1, 3, 6, 11, 17, 25, 34, 44, 55, 72, 85, 106, 127};

static int dfs(int n, u128 diffs) {
    /* n marks placed: marks[0..n-1], increasing, marks[0]=0 */
    if (n == K - 1) {
        /* last mark must be L */
        u128 nd = 0;
        for (int i = 0; i < n; i++) {
            int d = L - marks[i];
            u128 bit = (u128)1 << d;
            if ((diffs | nd) & bit) return 0;
            nd |= bit;
        }
        marks[n] = L;
        memcpy(best, marks, sizeof(int) * K);
        return 1;
    }
    int remaining = K - n; /* marks still to place including the final L */
    for (int x = marks[n - 1] + 1; x < L; x++) {
        /* the r = remaining+1 marks from x..L (incl. x and L) need length ≥ G[remaining] */
        if (remaining < (int)(sizeof(G) / sizeof(G[0])) && L - x < G[remaining]) break;
        u128 nd = 0;
        int ok = 1;
        for (int i = 0; i < n; i++) {
            u128 bit = (u128)1 << (x - marks[i]);
            if ((diffs | nd) & bit) { ok = 0; break; }
            nd |= bit;
        }
        if (!ok) continue;
        marks[n] = x;
        if (dfs(n + 1, diffs | nd)) return 1;
    }
    return 0;
}

static int exists_ruler(int length, int k) {
    L = length; K = k;
    if (k == 1) { best[0] = 0; return length == 0; }
    if (k == 2) { best[0] = 0; best[1] = length; return length >= 1; }
    marks[0] = 0;
    return dfs(1, 0);
}

int main(int argc, char **argv) {
    int nmax = argc > 1 ? atoi(argv[1]) : 60;
    if (nmax > 127) { fprintf(stderr, "NMAX ≤ 127\n"); return 1; }
    int h = 1;
    int wit[64]; int wk = 1; wit[0] = 1;
    printf("1 1 1\n");
    for (int N = 2; N <= nmax; N++) {
        if (exists_ruler(N - 1, h + 1)) {
            h++;
            wk = h;
            for (int i = 0; i < h; i++) wit[i] = best[i] + 1;
        }
        printf("%d %d", N, h);
        for (int i = 0; i < wk; i++) printf(" %d", wit[i]);
        printf("\n");
        fflush(stdout);
    }
    return 0;
}
