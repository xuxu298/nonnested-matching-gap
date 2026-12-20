"""Independent SAT check of the coloring, written from the definitions (it does not use the Lean file).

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


def construction(r, n):
    """List of blocks (one label per vertex, left to right) and the coloring. Needs r >= 2 and n >= 2."""
    N, t = n - 1, r - 1
    w = -(-N // t)  # ceil(N / t)
    q = max(0, n - (t - 1) * w)
    labels = [("X", 0)] * (N - q) + [("P", 0)] * (N - w) + [("Q", 0)] * q
    labels += [("B", i) for i in range(t - 1) for _ in range(N)]
    labels += [("S'", 0)] * q + [("S", v // w) for v in range(n - q)]
    labels += [("L", 0)] * N
    if r == 2:
        labels = [("Q", 0)] * N + [("S'", 0)] * n + [("L", 0)] * N

    def color(u, v):
        (a, i), (b, j) = labels[u], labels[v]
        if a == "X" or (a in "PQ" and b in ("P", "Q", "S'")) or (a == "Q" and b == "B"):
            return r - 2  # color x
        if b == "L" or a in ("S'", "S"):
            return r - 1  # color l
        if a in "PQ":
            return j  # P-B_j, P-S_j, Q-S_j
        return max(i, j) if b == "S" else i  # B_i-S_j; B_i-B_j and B_i-S'

    return len(labels), color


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
    assert m == (r - 1) * (n - 1) + 2 * n + (r - 2) * (n - 1) // (r - 1) - 1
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
    cases = [(2, n) for n in range(2, 8)] + [(3, n) for n in range(2, 9)] + [(4, n) for n in range(2, 8)] + [(5, n) for n in range(2, 7)]
    cases += [(6, 5), (6, 6), (7, 4), (8, 4)]
    if len(sys.argv) == 3:
        cases = [(int(sys.argv[1]), int(sys.argv[2]))]
        if min(cases[0]) < 2:
            sys.exit("use r >= 2 and n >= 2")
    results = [check(r, n) for r, n in cases]
    sys.exit(0 if all(results) else 1)
