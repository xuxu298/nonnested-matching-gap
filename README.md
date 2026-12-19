# A linear gap for monochromatic nonnested matchings in ordered complete graphs

**Result.** Fix r ≥ 3 colors. The number of vertices that forces a monochromatic nonnested matching with n edges exceeds the conjectured value (r−1)(n−1) + 2n by an amount that grows linearly in n. For r = 3 the bound is about 4.5n instead of 4n; for r ≥ 4 it is about (r + 2 − 1/(r−2))·n instead of (r+1)·n.

*Version 1.1 (December 2026) adds Theorem (c), which is at least as good as (a) and (b) for every r ≥ 4. Parts (a) and (b) are unchanged and remain our best bounds for r = 3.*

**Status, please read first**
- Found and proved by AI agents (Claude models) run by ATK. **Not peer reviewed**; no human mathematician has checked it. ATK is not affiliated with Anthropic.
- The proof is checked by Lean 4 + Mathlib (no `sorry`, standard axioms only) and the colorings are tested separately with a SAT solver for small (r, n).
- We did **not** refute the conjecture first: P. M. M. de Castro did, for all r, n ≥ 3, with a gap of at least 1 [1]. This note answers part of a question in Section 5 of [1]: *"how large the difference from the ordinary threshold can be"*. At least linear in n, for every fixed r ≥ 3.
- We found no earlier linear bound (searched 19 Dec 2026: arXiv, hexagonmath.org, GitHub). That is "not found", not "certainly new". Corrections are welcome.
- The exact value is still open for every r ≥ 3, and the two-color conjecture (3n−1) is **not** affected.

## Definitions

The vertices of the complete graph are ordered 0 < 1 < … < m−1. Two disjoint edges ab (a < b) and cd (c < d) are *nested* if a < c < d < b or c < a < b < d. A matching is *nonnested* if no two of its edges are nested. R(r, n) is the least m such that every r-coloring of the edges contains a monochromatic nonnested matching with n edges.

Barát, Gyárfás and Tóth conjectured [2, Conjecture 4.1(i)] that R(r, n) ≤ T(r, n) := (r−1)(n−1) + 2n, the Cockayne–Lorimer number for ordinary matchings. De Castro proved R(r, n) ≥ T(r, n) + 1 for all r, n ≥ 3 [1, Theorem 1.1].

## Theorem

For every r ≥ 3:

- **(a)** R(r, n) ≥ (2r+3)·⌊(n−1)/2⌋ + 1 for every n ≥ 1.
- **(b)** R(r, n) ≥ (2r+3)·(n−2)/2 + r + 1 for every even n ≥ 4.

For every r ≥ 4:

- **(c)** R(r, n) ≥ (r+1)(n−1) + ⌊(r−3)n/(r−2)⌋ + 1 for every n ≥ 1.

**Gap to T.** For r = 3, at least (n−3)/2 for odd n and (n−6)/2 for even n. For r ≥ 4, at least ⌊(r−3)n/(r−2)⌋ − 1. So for fixed r, as n grows, the ratio to T is asymptotically at least 9/8 for r = 3 and 1 + (r−3)/((r−2)(r+1)) for r ≥ 4 (11/10 for r = 4, 10/9 for r = 5). It tends to 1 as r grows.

**Comparison with [1], which gives T + 1.** For r = 3 this note is stronger only for odd n ≥ 7 and even n ≥ 10, and weaker for n = 3, 4, 6:

| r = 3, n | T = 4n−2 | de Castro, T+1 | this note | |
|---|---|---|---|---|
| 3 | 10 | 11 | 10 | weaker |
| 4 | 14 | 15 | 13 | weaker |
| 5 | 18 | 19 | 19 | equal |
| 6 | 22 | 23 | 22 | weaker |
| 7 | 26 | 27 | 28 | stronger |
| 8 | 30 | 31 | 31 | equal |
| 9 | 34 | 35 | 37 | stronger |
| 10 | 38 | 39 | 40 | stronger |
| 101 | 402 | 403 | 451 | stronger |

For r ≥ 4 and n ≥ 3, (c) is weaker than T + 1 only at (r, n) = (4, 3), and stronger for all n ≥ 6:

| (r, n) | T | de Castro, T+1 | (a) or (b) | (c) |
|---|---|---|---|---|
| (4, 3) | 12 | 13 | 12 | 12 |
| (4, 6) | 27 | 28 | 27 | 29 |
| (4, 101) | 502 | 503 | 551 | 551 |
| (5, 5) | 26 | 27 | 27 | 28 |
| (5, 10) | 56 | 57 | 58 | 61 |
| (5, 101) | 602 | 603 | 651 | 668 |
| (8, 101) | 902 | 903 | 951 | 985 |

An easy upper bound is R(r, n) ≤ 2r(n−1) + 2: with N = r(n−1)+1, the N edges {i, i+N} pairwise cross, so they are pairwise not nested, and n of them share a color. For r = 3 the truth is therefore between about 4.5n and 6n.

## Proof of (a) and (b)

Let s ≥ 1. We color the ordered complete graph on (2r+3)s vertices so that no monochromatic nonnested matching has more than 2s edges. For (a) take s = ⌊(n−1)/2⌋ (n ≤ 2 is trivial).

**Coloring.** Split the vertices into consecutive blocks V₀ < V₁ < … < V₍₂ᵣ₊₂₎ of size s. An edge has *type* ij (i ≤ j) if its smaller end is in Vᵢ and its larger end in Vⱼ. The color depends only on the type. If j ≥ 9 it is 3 + ⌊(j−9)/2⌋. For j ≤ 8 it is given by this table (row i, column j):

```
      j=0 1 2 3 4 5 6 7 8
i=0     A A A A A A A A A
i=1       A A B B A B C C
i=2         A A A A B C C
i=3           B B B B C C
i=4             B B B C C
i=5               C C C C
i=6                 C C C
i=7                   C C
i=8                     C
```

**Two facts.**
- (N) If i < i′ and j′ < j, then an edge of type ij and an edge of type i′j′ are nested.
- (W) Give each block Vᵢ a weight yᵢ ≥ 0 with Σyᵢ = 4. If yᵢ + yⱼ ≥ 2 for the type ij of every edge of a matching M, then |M| ≤ 2s. Indeed the ends of M are distinct vertices, so 2|M| ≤ Σᵥ y(v) = 4s.

We write y as a multiset of four blocks; for example {0,0,2,2} means y₀ = y₂ = 2. Let M be a monochromatic nonnested matching.

**Color 3+k.** Every edge has its larger end in V₍₉₊₂ₖ₎ ∪ V₍₁₀₊₂ₖ₎, a set of 2s vertices, so |M| ≤ 2s.

**Color A.**
1. M has an edge p of type 15 and an edge q of type 11 or 12. Take {0,1,2,5}. The A-types of weight below 2 are 03, 04, 06, 07, 08, 23, 24. By (N), 06, 07, 08 surround p; 03, 04 surround q; 23, 24 lie inside p. So none of them occurs in M.
2. M has an edge p of type 15 but none of type 11 or 12. Take {0,0,5,5}. The remaining uncovered types 22, 23, 24 lie inside p.
3. M has no edge of type 15 but has an edge q of type 11. Take {0,1,2,2}. The uncovered types 0j with j ≥ 3 surround q.
4. M has no edge of type 15 or 11. Take {0,0,2,2}. Every other A-type meets V₀ ∪ V₂.

**Color B.**
1. M has an edge p of type 16 or 26. Take {1,1,6,6}. The uncovered types 33, 34, 35, 44, 45 lie inside p.
2. Otherwise take {3,3,4,4}. Every B-type except 16 and 26 meets V₃ ∪ V₄.

**Color C.**
1. M has an edge p of type 55, 56 or 66. Take {5,6,7,8}. The uncovered types i7, i8 with 1 ≤ i ≤ 4 surround p.
2. Otherwise every edge meets V₇ ∪ V₈. Take {7,7,8,8}.

In every case (W) gives |M| ≤ 2s. This proves (a).

For (b), put r new vertices d₁ < … < dᵣ before all the others and give color i to every edge whose smaller end is dᵢ. Each color gains at most one edge, so with s = (n−2)/2 no monochromatic nonnested matching has more than 2s + 1 = n − 1 edges. ∎

## Proof of (c)

Let r ≥ 4 and n ≥ 2 (n = 1 is trivial). Put N = n − 1, t = r − 2 and w = ⌈n/t⌉; then 1 ≤ w ≤ N.

**Blocks**, from left to right: X, P, B₀, …, B₍ₜ₋₁₎, S₀, …, S₍ₜ₋₁₎, L, with |X| = |Bᵢ| = |L| = N and |P| = N − w. The blocks Sᵢ have n vertices in total and at most w each (fill S₀, S₁, … in turn; this is possible because tw ≥ n, and some of the last ones may be empty). Let S be their union. The number of vertices is

N + (N−w) + tN + n + N = (r+1)(n−1) + n − ⌈n/(r−2)⌉ = (r+1)(n−1) + ⌊(r−3)n/(r−2)⌋.

**Coloring.**
- Color x: every edge that meets X, and every edge inside P.
- Color ℓ: every remaining edge that meets L, and every edge inside S.
- Main colors 0, …, t−1 for the rest: P–Bᵢ and P–Sᵢ get color i; an edge from Bᵢ to Bⱼ with i ≤ j gets color i; an edge between Bᵢ and Sⱼ gets color max(i, j).

**Two facts** about a matching M. If every edge of M meets a vertex set C, then |M| ≤ |C|. If every edge of M lies inside a vertex set D, then |M| ≤ |D|/2.

Let M be a monochromatic nonnested matching. We show |M| ≤ N = n − 1.

**Color x.** If every edge meets X, then |M| ≤ |X| = N. Otherwise some p in M lies inside P. An edge from X to a vertex to the right of P would surround p. So M lies inside X ∪ P and |M| ≤ (2N−w)/2 ≤ N.

**Color ℓ.** If every edge meets L, then |M| ≤ |L| = N. Otherwise some p in M lies inside S. An edge of color ℓ that starts to the left of S ends in L, so it would surround p. So M lies inside S ∪ L, which has 2N + 1 vertices, and |M| ≤ N.

**Main color k.** The edges of color k are of type P–Bₖ, P–Sₖ, Bₖ–Bⱼ (j ≥ k), Bₖ–Sⱼ (j ≤ k) and Bᵢ–Sₖ (i < k).
1. Some p in M is of type P–Sₖ or Bᵢ–Sₖ with i < k. Then every edge of M meets P ∪ Sₖ: the only types that do not are Bₖ–Bⱼ (j ≥ k) and Bₖ–Sⱼ (j < k), and such an edge starts to the right of the left end of p and ends to the left of Sₖ, so it lies inside p. Hence |M| ≤ (N−w) + w = N.
2. Otherwise only the types P–Bₖ, Bₖ–Bⱼ and Bₖ–Sⱼ occur, so every edge meets Bₖ and |M| ≤ N. ∎

## Check it yourself

**Lean** (Lean 4.37.1, Mathlib v4.37.1). Needs [elan](https://github.com/leanprover/elan) and about 8 GB of disk for the Mathlib cache:

```
lake update && lake exe cache get
lake env lean Nonnested.lean
lake env lean NonnestedEven.lean
lake env lean NonnestedGeneral.lean
```

Each command must print no error, and for every theorem the line `depends on axioms: [propext, Classical.choice, Quot.sound]`.

The Lean theorems say that a coloring with no monochromatic nonnested matching of size n exists on every number m of vertices up to the stated bound, which is the same as the lower bound on R(r, n).

| file | theorem | states |
|---|---|---|
| `Nonnested.lean` | `nonnested_ramsey_lower` | (a) |
| `NonnestedEven.lean` | `nonnested_ramsey_lower` | (a), same proof |
| | `nonnested_ramsey_lower_even` | (b), with n = 2s+2 |
| | `gap_linear` | for n = 2g+5, a good coloring on T(r, n) + g vertices |
| `NonnestedGeneral.lean` | `nonnested_ramsey_lower_general` | (c) |

**SAT**, written from the definitions without using the Lean files (Python 3.10, python-sat):

```
pip install -r requirements.txt
python verify_sat.py        # (a) and (b)
python verify_general.py    # (c)
```

For other cases pass r and n, for example `python verify_sat.py 3 9` (r ≥ 3, n ≥ 3) or `python verify_general.py 5 9` (r ≥ 4, n ≥ 2). For each (r, n) they must report that no color has a nonnested matching with n edges and every color has one with n−1 edges.

## How it was found

A SAT search over colorings that are constant on pairs of blocks showed the gap growing with n. Linear programming then gave its limit, which for r = 3 first appeared as 17/4 and then 9/2. The nine-block table above was picked from several hundred solutions because it has the shortest case analysis.

For (c), the same search with five colors gave a pattern with limit 20/3. Its structure generalizes to every r ≥ 4 as described above. A second AI agent, asked to refute the first version of (c), instead improved it slightly to the form stated here.

## References

1. P. M. M. de Castro, *Counterexamples to the multicolor nonnested matching conjecture*, hexagonmath.org 2610.00329v1 (Oct 2026), https://hexagonmath.org/pdf/2610.00329v1
2. J. Barát, A. Gyárfás, G. Tóth, *Monochromatic spanning trees and matchings in ordered complete graphs*, arXiv:2210.10135 (2022), J. Graph Theory, doi:10.1002/jgt.23058, https://arxiv.org/abs/2210.10135

## License and contact

MIT (see LICENSE). Found an error, or an earlier linear bound? Please open an issue.
