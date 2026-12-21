"""Is there an r-coloring of the edges of the ordered K_m with no monochromatic nonnested matching with n edges?

Run:  python solve.py r n m [options]      (see README.md; needs sweep.so and Linux)

Variable x(e, c): edge e has color c. Every edge has exactly one color. No nonnested matching with n edges is
monochromatic: --mode full loads all these clauses first, --mode lazy adds violated ones round by round.
"""
import argparse
import ctypes
import itertools
import math
import os
import resource
import sys
import time

from pysat.solvers import Solver

import brute_force

P = argparse.ArgumentParser()
for name in "rnm":
    P.add_argument(name, type=int)
P.add_argument("--solver", default="glucose42")
P.add_argument("--mode", default="full", choices=["full", "lazy", "checksym"],
               help="checksym: go through all colorings and test that the symmetry breaking keeps one of each class")
P.add_argument("--order", default="middle", choices=["long", "short", "middle"], help="order in which edges are read")
P.add_argument("--sym", default="color+reverse", choices=["none", "color", "color+reverse"])
P.add_argument("--prefix", type=int, default=40, help="number of leading edges used in the reversal constraint")
P.add_argument("--k", type=int, default=20000, help="lazy mode: matchings added per round, at most")
P.add_argument("--reuse", type=int, default=500, help="lazy mode: uses of one edge per round, at most")
P.add_argument("--tick", type=float, default=600, help="seconds between progress lines")
P.add_argument("--coloring", default="",
               help="file with one line of colors, edges in lexicographic order: test whether the formula accepts "
                    "this coloring (after moving it to the smallest member of its symmetry class)")
a = P.parse_args()
r, n, m = a.r, a.n, a.m
t0 = time.time()


def log(*s):
    print(time.strftime("%Y-%m-%d %H:%M:%S"), f"[{time.time() - t0:.0f}s]", *s, flush=True)


LIB = ctypes.CDLL(os.path.join(os.path.dirname(os.path.abspath(__file__)), "sweep.so"))
LIB.list_all.restype = LIB.find_mono.restype = ctypes.c_int64
E = list(itertools.combinations(range(m), 2))
index = {e: i for i, e in enumerate(E)}
N = len(E)
x = lambda e, c: 1 + r * e + c
top = r * N
stats = dict(round=0, clauses=0)


def rss():
    return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024


def start_ticker():
    """A light child process that prints progress from /proc (the solver holds the GIL, so a thread could not)."""
    parent = os.getpid()
    if os.fork():
        return
    hz = os.sysconf("SC_CLK_TCK")
    while True:
        end = time.time() + a.tick
        while time.time() < end:
            time.sleep(0.5)
            if os.getppid() != parent:
                os._exit(0)
        f = open(f"/proc/{parent}/stat").read().rsplit(")", 1)[1].split()
        log(f"progress: still running, CPU {(int(f[11]) + int(f[12])) / hz:.0f}s, RSS {int(f[21]) * 4 // 1024} MB")


log("case", (r, n, m), vars(a))
S = Solver(name=a.solver)


def add(clause):
    stats["clauses"] += 1
    S.add_clause(clause)


# Exactly one color per edge.
for e in range(N):
    add([x(e, c) for c in range(r)])
    for c, d in itertools.combinations(range(r), 2):
        add([-x(e, c), -x(e, d)])

# Symmetry breaking: keep the lexicographically smallest member of each class, the colors being read along `seq`.
key = {"long": lambda i: (-(E[i][1] - E[i][0]), E[i]),
       "short": lambda i: (E[i][1] - E[i][0], abs(sum(E[i]) - m + 1), E[i]),
       "middle": lambda i: (abs(E[i][1] - E[i][0] - m / 2), abs(sum(E[i]) - m + 1), E[i])}[a.order]
seq = sorted(range(N), key=key)
rev = [index[(m - 1 - q, m - 1 - p)] for p, q in E]      # edge -> its image under i -> m-1-i
if a.sym != "none":                     # color c >= 1 may be used at position i only if c-1 was used before i
    for c in range(1, r):
        before = None                   # variable: color c-1 occurs in seq[:i]
        for e in seq:
            if before is None:
                add([-x(e, c)])
            else:
                add([-x(e, c), before])
            top += 1
            s = top                     # s -> (before or x(e, c-1))
            add([-s, x(e, c - 1)] + ([before] if before else []))
            before = s
if a.sym == "color+reverse":            # X <= pi(reversed X) for all color permutations pi, on the first a.prefix positions
    for pi in itertools.permutations(range(r)):
        # Y[i] = pi[X[rev(seq i)]]; equal = "all earlier positions agree"
        inv = [pi.index(c) for c in range(r)]
        equal = None
        for i in seq[:a.prefix]:
            j = rev[i]
            pre = [-equal] if equal else []
            for c in range(r):
                for d in range(c):
                    add(pre + [-x(i, c), -x(j, inv[d])])        # forbid X[i] = c > Y[i] = d
            top += 1
            for c in range(r):
                add(pre + [-x(i, c), -x(j, inv[c]), top])       # still equal, so the next `equal` holds
            equal = top
log("variables", top, "| clauses before the matchings", stats["clauses"])

if a.mode == "checksym":                # all r^N colorings: each class (color permutation x reversal) must keep >= 1 member
    kept = {}
    perms = list(itertools.permutations(range(r)))
    for X in itertools.product(range(r), repeat=N):
        g = min(tuple(p[X[j]] for j in J) for J in (range(N), rev) for p in perms)
        kept[g] = kept.get(g, 0) + bool(S.solve(assumptions=[x(e, X[e]) for e in range(N)]))
    log("symmetry check: colorings", r ** N, "| classes", len(kept), "| classes that lost every member",
        sum(v == 0 for v in kept.values()), "| members kept", sum(kept.values()))
    sys.exit()

total = LIB.list_all(m, n, None)
formula = math.comb(m, 2 * n) * math.comb(2 * n, n) // (n + 1)
log("nonnested matchings (sweep)", total, "| formula C(m,2n)*Catalan(n)", formula, "| equal" if total == formula else "| DIFFERENT")
assert total == formula
start_ticker()
if a.mode == "full":
    B = (ctypes.c_int32 * (total * n))()
    LIB.list_all(m, n, B)
    for i in range(0, total * n, n):
        g = B[i:i + n]
        for c in range(r):
            add([-(1 + r * e + c) for e in g])
    del B
    log("loaded", total * r, "matching clauses, RSS", rss(), "MB")

if a.coloring:                          # control: the full formula with a known coloring fixed
    X = list(map(int, open(a.coloring).read().strip()))
    assert len(X) == N and a.mode == "full"
    good, largest = brute_force.check(m, n, r, brute_force.parse("".join(map(str, X)), m))
    g = min(([p[X[J[e]]] for e in range(N)] for J in (range(N), rev) for p in itertools.permutations(range(r))),
            key=lambda Y: [Y[i] for i in seq])
    q = S.solve(assumptions=[x(e, g[e]) for e in range(N)])
    log("RESULT coloring", (r, n, m), "brute force:", "good" if good else "NOT good", largest,
        "| formula", "ACCEPTS it" if q else "REJECTS it")
    sys.exit()


def solve():
    if not a.solver.startswith(("glucose", "maple", "minisat")):
        return S.solve()
    while True:                         # the conflict budget only serves to print statistics; learned clauses are kept
        S.conf_budget(1000000)
        q = S.solve_limited()
        if q is not None:
            return q
        log("progress:", S.accum_stats(), f"CPU {time.process_time():.0f}s")


W = (ctypes.c_int32 * (a.k * n))()
T = ctypes.c_int64()
t_solve = t_find = last = 0
while True:
    stats["round"] += 1
    u = time.time()
    answer = solve()
    t_solve += time.time() - u
    if not answer:
        break
    M = S.get_model()
    C = (ctypes.c_int8 * N)()
    for e in range(N):
        C[e] = [c for c in range(r) if M[x(e, c) - 1] > 0][0]
    u = time.time()
    w = LIB.find_mono(m, n, r, C, ctypes.c_int64(a.k), a.reuse, stats["round"], W, ctypes.byref(T))
    t_find += time.time() - u
    stats["monochromatic"] = T.value
    if w == 0:
        break
    for i in range(0, w * n, n):
        g = W[i:i + n]
        for c in range(r):
            add([-(1 + r * e + c) for e in g])
    if time.time() - last > min(60, a.tick):
        last = time.time()
        log(stats, f"solving {t_solve:.0f}s, finding {t_find:.0f}s, RSS {rss()} MB")
log("final", stats, f"solving {t_solve:.1f}s, finding {t_find:.1f}s, RSS {rss()} MB")
if answer:
    s = "".join(map(str, C))
    good, largest = brute_force.check(m, n, r, brute_force.parse(s, m))
    log("RESULT", (r, n, m), "a good coloring EXISTS" if good else "ERROR: the coloring fails the brute-force check",
        "| largest nonnested matching per color", largest)
    print("coloring", s, flush=True)
else:
    log("RESULT", (r, n, m), "NO good coloring (UNSAT)")
