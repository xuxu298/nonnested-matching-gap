"""Tests one coloring by exhaustive search, STRAIGHT FROM THE DEFINITION. Uses neither sweep.cpp nor a SAT solver.

Goes through all sets of n edges of one color (in lexicographic order) and cuts a branch as soon as two edges
share a vertex or are nested.

Run:  python brute_force.py r n m COLORS      (COLORS: one digit per edge, edges in lexicographic order)
"""
import itertools
import sys


def compatible(e, f):
    a, b = e
    c, d = f
    if len({a, b, c, d}) < 4:
        return False
    return not (a < c < d < b or c < a < b < d)


def find_matching(edges, n):
    """One nonnested matching with n edges from the given list of edges, or None."""
    def go(chosen, rest):
        if len(chosen) == n:
            return chosen
        for i, e in enumerate(rest):
            if len(chosen) + len(rest) - i < n:
                return None
            found = go(chosen + [e], [f for f in rest[i + 1:] if compatible(e, f)])
            if found:
                return found
        return None
    return go([], list(edges))


def check(m, n, r, color):
    """color: dict (a, b) -> color. Returns (good?, size of the largest nonnested matching in each color)."""
    E = list(itertools.combinations(range(m), 2))
    assert set(color) == set(E) and all(0 <= v < r for v in color.values())
    largest = []
    for c in range(r):
        edges = [e for e in E if color[e] == c]
        k = 0
        while find_matching(edges, k + 1):
            k += 1
        largest.append(k)
    return max(largest) < n, largest


def parse(text, m):
    E = list(itertools.combinations(range(m), 2))
    s = text.strip()
    assert len(s) == len(E)
    return dict(zip(E, map(int, s)))


if __name__ == "__main__":
    r, n, m = map(int, sys.argv[1:4])
    print(check(m, n, r, parse(sys.argv[4], m)))
