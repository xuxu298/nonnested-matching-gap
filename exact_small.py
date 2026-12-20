"""Exact values R(r, n) for a few small (r, n), by one plain SAT question per case.

Variables: one per (edge, color). Clauses: every edge has a color; no nonnested matching with n edges
is monochromatic (all of them are listed). Unsatisfiable on m vertices means R(r, n) <= m. One symmetry
is removed: the color of edge (0, 1) is 0 and the color of (0, 2) is 0 or 1.

Run:  python exact_small.py             (default cases, a few seconds)
      python exact_small.py 5 3 15      (one case: r, n, m; this one took about 20 minutes)
"""
import sys
import time
from itertools import combinations

from pysat.solvers import Cadical153


def nonnested_perfect_matchings(k):
    """Index pairs of all perfect matchings without nested edges on 2k points: match i-th opener to i-th closer."""
    out = []

    def go(word, opened, closed):
        if len(word) == 2 * k:
            openers = [i for i, c in enumerate(word) if c]
            closers = [i for i, c in enumerate(word) if not c]
            out.append(list(zip(openers, closers)))
            return
        if opened < k:
            go(word + [1], opened + 1, closed)
        if closed < opened:
            go(word + [0], opened, closed + 1)

    go([], 0, 0)
    return out


def good_coloring_exists(r, n, m):
    index = {e: i for i, e in enumerate(combinations(range(m), 2))}
    var = lambda e, c: index[e] * r + c + 1
    with Cadical153() as solver:
        for e in index:
            solver.add_clause([var(e, c) for c in range(r)])
        solver.add_clause([var((0, 1), 0)])
        solver.add_clause([var((0, 2), 0), var((0, 2), 1)])
        patterns = nonnested_perfect_matchings(n)
        for pts in combinations(range(m), 2 * n):
            for pattern in patterns:
                edges = [(pts[i], pts[j]) for i, j in pattern]
                for c in range(r):
                    solver.add_clause([-var(e, c) for e in edges])
        return solver.solve()


if __name__ == "__main__":
    cases = [(3, 3, 10), (3, 3, 11), (4, 3, 12), (4, 3, 13), (3, 4, 14), (3, 4, 15)]
    if len(sys.argv) == 4:
        cases = [tuple(map(int, sys.argv[1:4]))]
    for r, n, m in cases:
        start = time.time()
        found = good_coloring_exists(r, n, m)
        print(f"r={r} n={n} m={m}: {'good coloring exists, R > m' if found else 'no good coloring, R <= m'}"
              f"  ({time.time() - start:.1f}s)", flush=True)
