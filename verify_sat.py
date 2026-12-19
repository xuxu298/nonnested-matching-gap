"""Independent SAT check of the coloring, written from the definitions (it does not use the Lean files).

For each (r, n) it builds the coloring and asks a SAT solver, color by color:
  * is there a nonnested matching with n edges?      expected: no, for every color
  * is there a nonnested matching with n - 1 edges?  expected: yes, for every color (so the test is not vacuous)

Run:  python verify_sat.py            (default cases, a few seconds)
      python verify_sat.py 3 9        (one case: r = 3, n = 9)
"""
import sys
import time
from itertools import combinations

from pysat.card import CardEnc, EncType
from pysat.solvers import Cadical153

A = {(1, 1), (1, 2), (1, 5), (2, 2), (2, 3), (2, 4), (2, 5)}  # plus all (0, j), j <= 8
B = {(1, 3), (1, 4), (1, 6), (2, 6), (3, 3), (3, 4), (3, 5), (3, 6), (4, 4), (4, 5), (4, 6)}
C = {(5, 5), (5, 6), (6, 6)}  # plus all (i, 7), (i, 8), i >= 1


def type_color(i, j):
    """Color of an edge whose smaller end is in block i and larger end in block j (i <= j)."""
    if j >= 9:
        return 3 + (j - 9) // 2
    if i == 0 or (i, j) in A:
        return 0
    if j >= 7 or (i, j) in C:
        return 2
    assert (i, j) in B
    return 1


def construction(r, n):
    """(number of vertices, coloring). Odd n: blocks only. Even n: r extra vertices in front."""
    s = (n - 1) // 2
    front = 0 if n % 2 else r

    def color(u, v):
        return u if u < front else type_color((u - front) // s, (v - front) // s)

    return front + (2 * r + 3) * s, color


def has_nonnested_matching(edges, k):
    if len(edges) < k:
        return False
    clauses = []
    for (x, (a, b)), (y, (c, d)) in combinations(enumerate(edges, 1), 2):
        share_vertex = len({a, b, c, d}) < 4
        nested = a < c < d < b or c < a < b < d
        if share_vertex or nested:
            clauses.append([-x, -y])
    card = CardEnc.atleast(list(range(1, len(edges) + 1)), k, encoding=EncType.seqcounter)
    with Cadical153(bootstrap_with=clauses + card.clauses) as solver:
        return solver.solve()


def check(r, n):
    start = time.time()
    m, color = construction(r, n)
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
    # sanity: one color, 2k vertices => a nonnested matching with k edges exists, k+1 edges do not fit
    K8 = list(combinations(range(8), 2))
    assert has_nonnested_matching(K8, 4) and not has_nonnested_matching(K8, 5)
    cases = [(3, 3), (3, 5), (3, 7), (4, 5), (5, 5), (3, 9), (6, 7), (3, 4), (3, 6), (4, 6), (3, 10)]
    if len(sys.argv) == 3:
        cases = [(int(sys.argv[1]), int(sys.argv[2]))]
        if cases[0][0] < 3 or cases[0][1] < 3:
            sys.exit("use r >= 3 and n >= 3")
    results = [check(r, n) for r, n in cases]
    sys.exit(0 if all(results) else 1)
