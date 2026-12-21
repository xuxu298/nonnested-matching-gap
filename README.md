# A linear gap for monochromatic nonnested matchings in ordered complete graphs

**Result.** Let T(r, n) = (r−1)(n−1) + 2n be the number of vertices that was conjectured to force a monochromatic nonnested matching with n edges in every r-coloring of the ordered complete graph. For all r ≥ 2 and n ≥ 1,

> **R(r, n) ≥ T(r, n) + ⌊(r−2)(n−1)/(r−1)⌋.**

The new term is positive for all r, n ≥ 3. For r = 2 it is 0 and the bound is the known 3n − 1, so the result is new only for r ≥ 3. For fixed r ≥ 3 the threshold is at least about (r + 2 − 1/(r−1))·n, not (r+1)·n: 4.5n instead of 4n for three colors, 5.67n instead of 5n for four.

*Version 2.0 (December 2026) replaces the three separate bounds (a), (b), (c) of version 1.1 by this one, which is never weaker and has one short proof. Version 1.1 is still correct, only weaker, and stays available under its tag.*

*Updated 21 December 2026: R(3, 5) = 20 added; the theorem and its proof are unchanged.*

**Status, please read first**
- Found and proved by AI agents (Claude models) run by ATK. **Not peer reviewed**; no human has checked the mathematics. ATK is not affiliated with Anthropic.
- The proof is checked by Lean 4 + Mathlib (no `sorry`, standard axioms only) and the colorings are tested separately with a SAT solver for small (r, n).
- We did **not** refute the conjecture first: P. M. M. de Castro did, for all r, n ≥ 3, with a gap of at least 1 [1]. This note answers part of a question in Section 5 of [1]: *"how large the difference from the ordinary threshold can be"*.
- We found no earlier linear bound by others (searched 19 and 20 Dec 2026: arXiv, hexagonmath.org, GitHub). That is "not found", not "certainly new". Corrections are welcome.
- We do not know whether the bound is sharp. A computer check shows that it is for (r, n) = (3, 3), (3, 4), (3, 5), (4, 3) and (5, 3) (see below). Only in the case (3, 5) is it larger than the bound T + 1 of [1]: there T = 18 and R(3, 5) = 20. In the other four cases it equals T + 1.

## Definitions

The vertices of the complete graph are ordered 0 < 1 < … < m−1. Two disjoint edges ab (a < b) and cd (c < d) are *nested* if a < c < d < b or c < a < b < d; the outer edge *surrounds* the inner one. A matching is *nonnested* if no two of its edges are nested. R(r, n) is the least m such that every r-coloring of the edges contains a monochromatic nonnested matching with n edges.

Barát, Gyárfás and Tóth conjectured [2, Conjecture 4.1(i)] that R(r, n) ≤ T(r, n), the Cockayne–Lorimer number for ordinary matchings. De Castro proved R(r, n) ≥ T(r, n) + 1 for all r, n ≥ 3 [1, Theorem 1.1].

## Comparison

The new term ⌊(r−2)(n−1)/(r−1)⌋ is at least 1 for all r, n ≥ 3, so the bound is never below that of [1] there. The two are equal only for n = 3 (every r ≥ 3) and for (r, n) = (3, 4); everywhere else this bound is larger. For r = 3 it is larger from n = 5 on.

| (r, n) | T | de Castro, T+1 | v1.1 | this note |
|---|---|---|---|---|
| (3, 3) | 10 | 11 | 10 | 11 |
| (3, 5) | 18 | 19 | 19 | 20 |
| (3, 9) | 34 | 35 | 37 | 38 |
| (3, 101) | 402 | 403 | 451 | 452 |
| (4, 3) | 12 | 13 | 12 | 13 |
| (4, 10) | 47 | 48 | 51 | 53 |
| (4, 101) | 502 | 503 | 551 | 568 |
| (5, 10) | 56 | 57 | 61 | 62 |
| (5, 101) | 602 | 603 | 668 | 677 |
| (8, 101) | 902 | 903 | 985 | 987 |

For r = 2 the new term is 0 and the formula reads 3n − 1, the conjectured value for two colors [2]. That conjecture is open and **not** affected by this note.

An easy upper bound is R(r, n) ≤ 2r(n−1) + 2: with N = r(n−1)+1, the N edges {i, i+N} pairwise cross, so they are pairwise not nested, and n of them share a color. For r = 3 the truth is therefore between about 4.5n and 6n.

## Proof

For n = 1 the claim is R ≥ 2. Let n ≥ 2 and first let r ≥ 3. Put

N = n − 1,  t = r − 1 ≥ 2,  w = ⌈N/t⌉,  q = max(0, n − (t−1)w).

Then 1 ≤ w ≤ N. From tw ≥ N we get q ≤ w + 1. Also q ≤ N: if w < N this follows from q ≤ w + 1, and if w = N then q = max(0, N + 1 − (t−1)N) ≤ 1.

**Blocks**, from left to right: X, P, Q, B₀, …, B₍ₜ₋₂₎, S′, S₀, …, S₍ₜ₋₂₎, L, with

|X| = N − q,  |P| = N − w,  |Q| = |S′| = q,  |Bᵢ| = |L| = N.

The blocks S₀, …, S₍ₜ₋₂₎ have at most w vertices each and n − q in total; this is possible because (t−1)w ≥ n − q. Let S be the union of S′ and all Sⱼ, so |S| = n. The number of vertices is

(N−q) + (N−w) + q + (t−1)N + n + N = (r+2)N + 1 − ⌈N/(r−1)⌉ = T(r, n) − 1 + ⌊(r−2)(n−1)/(r−1)⌋.

**Coloring** with r colors x, ℓ, 0, …, t−2:
- Color x: every edge that meets X; every edge inside P ∪ Q; every edge from P ∪ Q to S′; every edge from Q to some Bⱼ.
- Color ℓ: every remaining edge that meets L; every edge inside S.
- Main colors: P–Bᵢ, P–Sᵢ and Q–Sᵢ get color i; an edge from Bᵢ to Bⱼ with i ≤ j gets color i; Bᵢ–S′ gets color i; Bᵢ–Sⱼ gets color max(i, j).

**One fact** about a matching M. If vertices have weights y(v) ≥ 0 and y(u) + y(v) ≥ 1 for every edge uv of M, then |M| ≤ Σ y(v), because the ends of M are distinct vertices. In particular |M| ≤ |C| if every edge meets C, and |M| ≤ |D|/2 if every edge lies inside D.

Let M be a monochromatic nonnested matching. We show |M| ≤ N = n − 1.

**Color x.** Call an edge of M *inner* if it lies inside P ∪ Q, and *long* if it goes from Q to some Bⱼ. An edge from X to a vertex right of Q surrounds every inner edge. An edge from P to S′ surrounds every long edge.
1. No inner and no long edge. Every edge meets X or goes from P ∪ Q to S′, so it meets X ∪ S′, and |M| ≤ (N−q) + q = N.
2. An inner edge but no long edge. Edges from P ∪ Q to S′ may occur. Every edge lies inside X ∪ P ∪ Q ∪ S′, so |M| ≤ (2N − w + q)/2 ≤ (2N+1)/2, because q ≤ w + 1.
3. A long edge but no inner edge. Every edge meets X ∪ Q, so |M| ≤ (N−q) + q = N.
4. Both. No edge goes from P to S′. Every edge lies inside X ∪ P ∪ Q or starts in Q. Take weight 1 on Q and 1/2 on X ∪ P: |M| ≤ q + (2N − q − w)/2 = (2N + q − w)/2 ≤ (2N+1)/2.

**Color ℓ.** If every edge meets L, then |M| ≤ |L| = N. Otherwise some p in M lies inside S. An edge of color ℓ that starts to the left of S ends in L, so it would surround p. So M lies inside S ∪ L, which has 2N + 1 vertices, and |M| ≤ N.

**Main color k.** The types of color k are P–Bₖ, P–Sₖ, Q–Sₖ, Bₖ–Bⱼ (j ≥ k), Bₖ–S′, Bₖ–Sⱼ (j ≤ k) and Bᵢ–Sₖ (i < k).
1. Some p in M is of type P–Sₖ, Q–Sₖ or Bᵢ–Sₖ with i < k. Then every edge of M meets P ∪ Sₖ: the only types that do not are Bₖ–Bⱼ, Bₖ–S′ and Bₖ–Sⱼ with j < k, and such an edge starts to the right of the left end of p and ends to the left of Sₖ, so it lies inside p. Hence |M| ≤ (N−w) + w = N.
2. Otherwise every edge of M meets Bₖ and |M| ≤ N.

**Two colors.** For r = 2 use only three blocks Q, S′, L with |Q| = |L| = N and |S′| = n, so 3n − 2 vertices. Color x: edges inside Q and from Q to S′. Color ℓ: all other edges. A matching of color x lies inside Q ∪ S′, which has 2N + 1 vertices, so |M| ≤ N. The argument for color ℓ is the one above with S = S′. ∎

## Check it yourself

**Lean** (Lean 4.37.1, Mathlib v4.37.1). Needs [elan](https://github.com/leanprover/elan) and about 8 GB of disk for the Mathlib cache:

```
lake update && lake exe cache get
lake env lean Nonnested.lean
```

It must print no error, and the line `'nonnested_ramsey_lower' depends on axioms: [propext, Classical.choice, Quot.sound]`.

The Lean theorem says that for r ≥ 2, n ≥ 1 and every number m < T(r, n) + ⌊(r−2)(n−1)/(r−1)⌋ of vertices there is an r-coloring with no monochromatic nonnested matching of size n. This is the same as the lower bound on R(r, n).

**SAT**, written from the definitions without using the Lean file (Python 3.10, python-sat):

```
pip install -r requirements.txt
python verify_sat.py        # the coloring, 28 small cases, a few seconds
python exact_small.py       # exact values, a few seconds
```

For other cases pass r and n, for example `python verify_sat.py 3 9`. For each (r, n) it must report that no color has a nonnested matching with n edges and every color has one with n−1 edges.

`exact_small.py` lists every nonnested matching with n edges and asks whether any coloring at all avoids them. It answers no for (r, n, m) = (3, 3, 11), (3, 4, 15), (3, 5, 20), (4, 3, 13) and (5, 3, 15). Together with the lower bound this gives R(3, 3) = 11, R(3, 4) = 15, R(3, 5) = 20, R(4, 3) = 13 and R(5, 3) = 15. Two cases are not in the default run: `python exact_small.py 5 3 15` (about 20 minutes) and `python exact_small.py 3 5 20` (about 3.2 hours). For (3, 5, 20) a second, separately written program with another solver (Glucose 4.2), another symmetry breaking and another way of listing the matchings gave the same answer in about 1.8 hours; that program is in `second_check/`. We rely on the solvers here; no separate proof certificate is included. For (4, 4), where our bound is 19, the solver gave no answer in about eight hours.

## How it was found

Version 1.1 came from a SAT search over colorings that are constant on pairs of blocks, followed by linear programming. The same search, left running overnight, found one four-color pattern with 28/5 vertices per edge, above the 11/2 of version 1.1. Linear programming improved its block sizes to 17/3. The values 9/2 (r = 3) and 17/3 (r = 4) both fit r + 2 − 1/(r−1), and the structure of the pattern gave the general coloring above. Our search, which was not exhaustive, found nothing better.

## References

1. P. M. M. de Castro, *Counterexamples to the multicolor nonnested matching conjecture*, hexagonmath.org 2610.00329v1 (Oct 2026), https://hexagonmath.org/pdf/2610.00329v1
2. J. Barát, A. Gyárfás, G. Tóth, *Monochromatic spanning trees and matchings in ordered complete graphs*, arXiv:2210.10135 (2022), J. Graph Theory, doi:10.1002/jgt.23058, https://arxiv.org/abs/2210.10135

## License and contact

MIT (see LICENSE). Found an error, or an earlier linear bound? Please open an issue.
