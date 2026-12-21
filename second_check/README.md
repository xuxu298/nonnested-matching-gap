# Second check of small exact values, in particular R(3, 5) ≤ 20

Written from the definitions, separately from `../exact_small.py` (by an AI agent of the same model family, so not independent of the model). Differences: solver Glucose 4.2 instead of CaDiCaL 1.5.3; exactly one color per edge instead of at least one; matchings listed by a left-to-right sweep (`sweep.cpp`), their number compared with C(m, 2n)·Catalan(n); stronger symmetry breaking; every coloring found is tested by `brute_force.py`.

**Run** (Linux, g++, Python 3.10, `pip install -r ../requirements.txt`):
```
g++ -O3 -shared -fPIC sweep.cpp -o sweep.so
python solve.py 3 4 14        # a good coloring EXISTS
python solve.py 3 4 15        # NO good coloring, about 2 seconds
python solve.py 3 5 20        # NO good coloring, about 1.8 hours and 1.6 GB of memory
python solve.py 3 5 19 --coloring coloring_3_5_19.txt       # control: the formula ACCEPTS the coloring of the note
python solve.py 3 5 19 --coloring coloring_bad_3_5_19.txt   # control: it REJECTS a random coloring
python solve.py 3 2 5 --mode checksym                       # tests the symmetry breaking on all 3^10 colorings
```
**Why the symmetry breaking loses nothing.** Renaming colors and reversing the vertex order (i → m−1−i) both preserve "nested", so they map good colorings to good colorings. Read the colors along a fixed order of the edges and let X be the lexicographically smallest word in its class. Then color c first appears in X after color c−1, and X ≤ π(reversed X) for every color permutation π. The program demands the first condition, and the second only on the first 40 positions, which is weaker. So if a good coloring exists, X is still allowed.

**The original run.** `original_log_3_5_20.txt` is the unedited log of 20 December 2026: solving took 6,603 seconds, answer UNSAT ("KHONG co cach to tot" = "no good coloring"). It was made with the Vietnamese original of this program; names, comments and messages were translated afterwards, the option `--coloring` was added and `full` became the default mode. In the log, `san` = full, `giua` = middle, `mau+dao` = color+reverse, `lap` = reuse, `pha` = prefix. The long run was not repeated with the translation, but for (3, 5, 20) both versions pass the same 23,282,216 clauses in the same order to the solver (same MD5). No proof certificate (DRAT) was produced.

We did not find a coloring for (3, 5, 19) by search (stopped after 17 minutes); there the lower bound rests on the construction in the note.
