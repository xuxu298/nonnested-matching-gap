"""Independent SAT check of the coloring in Theorem (c), written from the definitions.

For each (r, n) with r >= 4 it must report: no color has a nonnested matching with n edges,
and every color has one with n - 1 edges (so the test is not vacuous).

Run next to verify_sat.py:  python verify_general.py          (default cases, under a minute)
                            python verify_general.py 5 9      (one case: r = 5, n = 9)
"""
import sys
import time
from itertools import combinations

from verify_sat import has_nonnested_matching


def construction(r, n):
    """List of blocks (one label per vertex, left to right) and the coloring."""
    N, t = n - 1, r - 2
    w = -(-n // t)  # ceil(n / t)
    labels = [("X", 0)] * N + [("P", 0)] * (N - w)
    labels += [("B", i) for i in range(t) for _ in range(N)]
    labels += [("S", v // w) for v in range(n)]
    labels += [("L", 0)] * N

    def color(u, v):
        (a, i), (b, j) = labels[u], labels[v]
        if a == "X" or (a == "P" and b == "P"):
            return r - 2  # color x
        if b == "L" or a == "S":
            return r - 1  # color l
        if a == "P":
            return j  # P-B_j, P-S_j
        return i if b == "B" else max(i, j)  # B_i-B_j, B_i-S_j

    return len(labels), color


def check(r, n):
    start = time.time()
    m, color = construction(r, n)
    assert m == (r + 1) * (n - 1) + (r - 3) * n // (r - 2)
    classes = [[] for _ in range(r)]
    for u, v in combinations(range(m), 2):
        classes[color(u, v)].append((u, v))
    size_n = [has_nonnested_matching(E, n) for E in classes]
    size_n1 = [has_nonnested_matching(E, n - 1) for E in classes]
    ok = not any(size_n) and all(size_n1)
    print(f"r={r} n={n} vertices={m}: size n found: {any(size_n)}; size n-1 found in every color: "
          f"{all(size_n1)}  {'OK' if ok else 'FAILED'}  ({time.time() - start:.1f}s)", flush=True)
    return ok


if __name__ == "__main__":
    cases = [(4, 3), (4, 4), (4, 6), (4, 7), (5, 4), (5, 5), (5, 6), (5, 8), (6, 5), (6, 6), (6, 8), (7, 6), (8, 6)]
    if len(sys.argv) == 3:
        cases = [(int(sys.argv[1]), int(sys.argv[2]))]
        if cases[0][0] < 4 or cases[0][1] < 2:
            sys.exit("Theorem (c) needs r >= 4; use n >= 2")
    results = [check(r, n) for r, n in cases]
    sys.exit(0 if all(results) else 1)
