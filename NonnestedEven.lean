import Mathlib

/-!
Linear lower bound for monochromatic non-nested matchings in ordered complete graphs.

Vertices are natural numbers `< m`. An edge is a pair `e` with `e.1 < e.2`.
`NNMatching m M` : `M` is a set of pairwise disjoint edges on `{0,…,m-1}`, no two of them nested.

Main result: for every `r ≥ 3` and every `s` there is an `r`-coloring of the edges of the
ordered complete graph on `(2r+3)s` vertices in which every monochromatic non-nested
matching has at most `2s` edges.
-/

open Finset

structure NNMatching (m : ℕ) (M : Finset (ℕ × ℕ)) : Prop where
  edge : ∀ e ∈ M, e.1 < e.2 ∧ e.2 < m
  disj : ∀ e ∈ M, ∀ f ∈ M, e ≠ f → e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2
  nonnested : ∀ e ∈ M, ∀ f ∈ M, ¬ (e.1 < f.1 ∧ f.2 < e.2)

/-- The 9-block pattern (0 = A, 1 = B, 2 = C), indexed by blocks `i ≤ j`. -/
def pat (i j : ℕ) : ℕ :=
  if i = 0 then 0
  else if 7 ≤ j then 2
  else if i = 1 then (if j = 3 ∨ j = 4 ∨ j = 6 then 1 else 0)
  else if i = 2 then (if j = 6 then 1 else 0)
  else if i = 3 ∨ i = 4 then 1
  else 2

/-- The coloring: `s` is the block size. Blocks `9+2k, 10+2k` form the group of color `3+k`. -/
def col (s u v : ℕ) : ℕ :=
  if 9 ≤ v / s then 3 + (v / s - 9) / 2 else pat (u / s) (v / s)

/-- Weighted counting: a half-integral vertex cover `y` (in half units) bounds the matching. -/
lemma count {m : ℕ} {M : Finset (ℕ × ℕ)} (h : NNMatching m M) (w : ℕ → ℕ)
    (hw : ∀ e ∈ M, 2 ≤ w e.1 + w e.2) : 2 * M.card ≤ ∑ v ∈ range m, w v := by
  have i1 : Set.InjOn Prod.fst (M : Set (ℕ × ℕ)) := by
    intro e he f hf hef
    by_contra hne
    exact (h.disj e he f hf hne).1 hef
  have i2 : Set.InjOn Prod.snd (M : Set (ℕ × ℕ)) := by
    intro e he f hf hef
    by_contra hne
    exact (h.disj e he f hf hne).2.2.2 hef
  have hd : Disjoint (M.image Prod.fst) (M.image Prod.snd) := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    obtain ⟨e, he, rfl⟩ := mem_image.1 hv
    obtain ⟨f, hf, hfe⟩ := mem_image.1 hv'
    by_cases hne : e = f
    · subst hne
      have := (h.edge e he).1
      omega
    · exact (h.disj e he f hf hne).2.1 hfe.symm
  calc 2 * M.card = ∑ e ∈ M, 2 := by simp [mul_comm]
    _ ≤ ∑ e ∈ M, (w e.1 + w e.2) := sum_le_sum hw
    _ = ∑ v ∈ M.image Prod.fst, w v + ∑ v ∈ M.image Prod.snd, w v := by
        rw [sum_add_distrib, sum_image i1, sum_image i2]
    _ = ∑ v ∈ M.image Prod.fst ∪ M.image Prod.snd, w v := (sum_union hd).symm
    _ ≤ ∑ v ∈ range m, w v := by
        apply sum_le_sum_of_subset
        intro v hv
        rcases mem_union.1 hv with hv | hv
        · obtain ⟨e, he, rfl⟩ := mem_image.1 hv
          have := h.edge e he
          exact mem_range.2 (by omega)
        · obtain ⟨e, he, rfl⟩ := mem_image.1 hv
          exact mem_range.2 (h.edge e he).2

lemma sum_blocks (s : ℕ) (hs : 0 < s) (y : ℕ → ℕ) (T : ℕ) :
    ∑ v ∈ range (T * s), y (v / s) = s * ∑ b ∈ range T, y b := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ, mul_add]
    congr 1
    rw [Finset.sum_congr rfl (g := fun _ => y T)]
    · simp
    · intro x hx
      have hx := mem_range.1 hx
      congr 1
      rw [mul_comm, Nat.mul_add_div hs, Nat.div_eq_of_lt hx, add_zero]

/-- Covering by blocks. -/
lemma cover {s T : ℕ} (hs : 0 < s) {M : Finset (ℕ × ℕ)} (h : NNMatching (T * s) M) (y : ℕ → ℕ)
    (hy : ∑ b ∈ range T, y b = 4) (hw : ∀ e ∈ M, 2 ≤ y (e.1 / s) + y (e.2 / s)) :
    M.card ≤ 2 * s := by
  have := count h (fun v => y (v / s)) hw
  rw [sum_blocks s hs y T, hy] at this
  omega

lemma block_nn {s m : ℕ} {M : Finset (ℕ × ℕ)} (h : NNMatching m M) {e f : ℕ × ℕ}
    (he : e ∈ M) (hf : f ∈ M) : ¬ (e.1 / s < f.1 / s ∧ f.2 / s < e.2 / s) := by
  rintro ⟨a, b⟩
  exact h.nonnested e he f hf ⟨lt_of_not_ge fun c => absurd (Nat.div_le_div_right (c := s) c) (by omega),
    lt_of_not_ge fun c => absurd (Nat.div_le_div_right (c := s) c) (by omega)⟩

/-- weight functions on blocks, in half units -/
def wt (a b c d : ℕ) (i : ℕ) : ℕ :=
  (if i = a then 1 else 0) + (if i = b then 1 else 0) + (if i = c then 1 else 0) + (if i = d then 1 else 0)

lemma wt_sum {T a b c d : ℕ} (ha : a < T) (hb : b < T) (hc : c < T) (hd : d < T) :
    ∑ i ∈ range T, wt a b c d i = 4 := by
  simp [wt, sum_add_distrib, ha, hb, hc, hd]

/-! Finite checks on the `9 × 9` pattern. `nst a b c d` : an edge in cell `(a,b)` surrounds cell `(c,d)`. -/
abbrev nst (a b c d : ℕ) : Prop := a < c ∧ d < b

set_option maxRecDepth 20000 in
lemma fA1 : ∀ j < 9, ∀ i < 9, i ≤ j → pat i j = 0 → ¬ nst i j 1 5 → ¬ nst 1 5 i j → ¬ nst i j 1 2 →
    2 ≤ wt 0 1 2 5 i + wt 0 1 2 5 j := by
  intro j hj i hi; interval_cases j <;> interval_cases i <;> decide
set_option maxRecDepth 20000 in
lemma fA2 : ∀ j < 9, ∀ i < 9, i ≤ j → pat i j = 0 → ¬ nst 1 5 i j → ¬ (i = 1 ∧ (j = 1 ∨ j = 2)) →
    2 ≤ wt 0 0 5 5 i + wt 0 0 5 5 j := by
  intro j hj i hi; interval_cases j <;> interval_cases i <;> decide
set_option maxRecDepth 20000 in
lemma fA3 : ∀ j < 9, ∀ i < 9, i ≤ j → pat i j = 0 → ¬ nst i j 1 1 → ¬ (i = 1 ∧ j = 5) →
    2 ≤ wt 0 1 2 2 i + wt 0 1 2 2 j := by
  intro j hj i hi; interval_cases j <;> interval_cases i <;> decide
set_option maxRecDepth 20000 in
lemma fA4 : ∀ j < 9, ∀ i < 9, i ≤ j → pat i j = 0 → ¬ (i = 1 ∧ j = 1) → ¬ (i = 1 ∧ j = 5) →
    2 ≤ wt 0 0 2 2 i + wt 0 0 2 2 j := by
  intro j hj i hi; interval_cases j <;> interval_cases i <;> decide
set_option maxRecDepth 20000 in
lemma fB1 : ∀ j < 9, ∀ i < 9, i ≤ j → pat i j = 1 → ¬ nst 2 6 i j →
    2 ≤ wt 1 1 6 6 i + wt 1 1 6 6 j := by
  intro j hj i hi; interval_cases j <;> interval_cases i <;> decide
set_option maxRecDepth 20000 in
lemma fB2 : ∀ j < 9, ∀ i < 9, i ≤ j → pat i j = 1 → ¬ ((i = 1 ∨ i = 2) ∧ j = 6) →
    2 ≤ wt 3 3 4 4 i + wt 3 3 4 4 j := by
  intro j hj i hi; interval_cases j <;> interval_cases i <;> decide
set_option maxRecDepth 20000 in
lemma fC1 : ∀ j < 9, ∀ i < 9, i ≤ j → pat i j = 2 → ¬ (i < 5 ∧ 6 < j) →
    2 ≤ wt 5 6 7 8 i + wt 5 6 7 8 j := by
  intro j hj i hi; interval_cases j <;> interval_cases i <;> decide
set_option maxRecDepth 20000 in
lemma fC2 : ∀ j < 9, ∀ i < 9, i ≤ j → pat i j = 2 → ¬ (5 ≤ i ∧ j ≤ 6) →
    2 ≤ wt 7 7 8 8 i + wt 7 7 8 8 j := by
  intro j hj i hi; interval_cases j <;> interval_cases i <;> decide

theorem mono_bound (r s : ℕ) (hr : 3 ≤ r) (hs : 0 < s) (M : Finset (ℕ × ℕ))
    (h : NNMatching ((2 * r + 3) * s) M) (k : ℕ) (hk : ∀ e ∈ M, col s e.1 e.2 = k) :
    M.card ≤ 2 * s := by
  have hle : ∀ e ∈ M, e.1 / s ≤ e.2 / s ∧ e.2 / s < 2 * r + 3 := fun e he =>
    ⟨Nat.div_le_div_right (h.edge e he).1.le, (Nat.div_lt_iff_lt_mul hs).2 (h.edge e he).2⟩
  by_cases hk3 : 3 ≤ k
  · -- color 3+k' : every edge ends in the two blocks of its group
    rcases M.eq_empty_or_nonempty with rfl | ⟨e0, he0⟩
    · simp
    have big : ∀ e ∈ M, 9 ≤ e.2 / s ∧ 3 + (e.2 / s - 9) / 2 = k := by
      intro e he
      have := hk e he
      unfold col at this
      split_ifs at this with h9
      · exact ⟨h9, this⟩
      · exfalso
        have : pat (e.1 / s) (e.2 / s) ≤ 2 := by unfold pat; split_ifs <;> omega
        omega
    have b0 := big e0 he0
    have l0 := hle e0 he0
    refine cover hs h (wt (2 * (k - 3) + 9) (2 * (k - 3) + 9) (2 * (k - 3) + 10) (2 * (k - 3) + 10))
      (wt_sum (by omega) (by omega) (by omega) (by omega)) ?_
    intro e he
    have := big e he
    have h2 : e.2 / s = 2 * (k - 3) + 9 ∨ e.2 / s = 2 * (k - 3) + 10 := by omega
    unfold wt
    rcases h2 with h2 | h2 <;> simp [h2]
  · -- colors A, B, C
    have base : ∀ e ∈ M, e.1 / s ≤ e.2 / s ∧ e.2 / s < 9 ∧ pat (e.1 / s) (e.2 / s) = k := by
      intro e he
      have h1 := hk e he
      unfold col at h1
      split_ifs at h1 with h9
      · omega
      · exact ⟨(hle e he).1, by omega, h1⟩
    have nn := fun e he f hf => block_nn (s := s) h (e := e) (f := f) he hf
    have fin : ∀ (a b c d : ℕ), a < 9 → b < 9 → c < 9 → d < 9 →
        (∀ e ∈ M, 2 ≤ wt a b c d (e.1 / s) + wt a b c d (e.2 / s)) → M.card ≤ 2 * s :=
      fun a b c d ha hb hc hd hw =>
        cover hs h _ (wt_sum (by omega) (by omega) (by omega) (by omega)) hw
    have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk' with rfl | rfl | rfl
    · -- color A
      by_cases h15 : ∃ e ∈ M, e.1 / s = 1 ∧ e.2 / s = 5
      · obtain ⟨p, hp, p1, p2⟩ := h15
        by_cases h1 : ∃ e ∈ M, e.1 / s = 1 ∧ (e.2 / s = 1 ∨ e.2 / s = 2)
        · obtain ⟨q, hq, q1, q2⟩ := h1
          refine fin 0 1 2 5 (by omega) (by omega) (by omega) (by omega) fun e he => ?_
          obtain ⟨c1, c2, c3⟩ := base e he
          have a2 := nn e he p hp
          have a3 := nn p hp e he
          have a4 := nn e he q hq
          rw [p1, p2] at a2 a3
          exact fA1 _ c2 _ (by omega) c1 c3 a2 a3 (fun ⟨x, y⟩ => a4 ⟨by omega, by omega⟩)
        · refine fin 0 0 5 5 (by omega) (by omega) (by omega) (by omega) fun e he => ?_
          obtain ⟨c1, c2, c3⟩ := base e he
          have a3 := nn p hp e he
          rw [p1, p2] at a3
          exact fA2 _ c2 _ (by omega) c1 c3 a3 (fun x => h1 ⟨e, he, x⟩)
      · by_cases h11 : ∃ e ∈ M, e.1 / s = 1 ∧ e.2 / s = 1
        · obtain ⟨p, hp, p1, p2⟩ := h11
          refine fin 0 1 2 2 (by omega) (by omega) (by omega) (by omega) fun e he => ?_
          obtain ⟨c1, c2, c3⟩ := base e he
          have a2 := nn e he p hp
          rw [p1, p2] at a2
          exact fA3 _ c2 _ (by omega) c1 c3 a2 (fun x => h15 ⟨e, he, x⟩)
        · refine fin 0 0 2 2 (by omega) (by omega) (by omega) (by omega) fun e he => ?_
          obtain ⟨c1, c2, c3⟩ := base e he
          exact fA4 _ c2 _ (by omega) c1 c3 (fun x => h11 ⟨e, he, x⟩) (fun x => h15 ⟨e, he, x⟩)
    · -- color B
      by_cases h6 : ∃ e ∈ M, (e.1 / s = 1 ∨ e.1 / s = 2) ∧ e.2 / s = 6
      · obtain ⟨p, hp, p1, p2⟩ := h6
        refine fin 1 1 6 6 (by omega) (by omega) (by omega) (by omega) fun e he => ?_
        obtain ⟨c1, c2, c3⟩ := base e he
        have a3 := nn p hp e he
        exact fB1 _ c2 _ (by omega) c1 c3 (fun ⟨x, y⟩ => a3 ⟨by omega, by omega⟩)
      · refine fin 3 3 4 4 (by omega) (by omega) (by omega) (by omega) fun e he => ?_
        obtain ⟨c1, c2, c3⟩ := base e he
        exact fB2 _ c2 _ (by omega) c1 c3 (fun x => h6 ⟨e, he, x⟩)
    · -- color C
      by_cases h5 : ∃ e ∈ M, 5 ≤ e.1 / s ∧ e.2 / s ≤ 6
      · obtain ⟨p, hp, p1, p2⟩ := h5
        refine fin 5 6 7 8 (by omega) (by omega) (by omega) (by omega) fun e he => ?_
        obtain ⟨c1, c2, c3⟩ := base e he
        have a3 := nn e he p hp
        exact fC1 _ c2 _ (by omega) c1 c3 (fun ⟨x, y⟩ => a3 ⟨by omega, by omega⟩)
      · refine fin 7 7 8 8 (by omega) (by omega) (by omega) (by omega) fun e he => ?_
        obtain ⟨c1, c2, c3⟩ := base e he
        exact fC2 _ c2 _ (by omega) c1 c3 (fun x => h5 ⟨e, he, x⟩)

/-- **Main theorem.** For all `r ≥ 3`, `n ≥ 1` and every `m ≤ (2r+3)⌊(n-1)/2⌋` the edges of the ordered
complete graph on `m` vertices have an `r`-coloring without a monochromatic non-nested matching of size `n`. -/
theorem nonnested_ramsey_lower (r n m : ℕ) (hr : 3 ≤ r) (hn : 1 ≤ n)
    (hm : m ≤ (2 * r + 3) * ((n - 1) / 2)) :
    ∃ c : ℕ → ℕ → ℕ, (∀ u v, u < v → v < m → c u v < r) ∧
      ∀ M : Finset (ℕ × ℕ), NNMatching m M → (∃ k, ∀ e ∈ M, c e.1 e.2 = k) → M.card < n := by
  rcases Nat.eq_zero_or_pos ((n - 1) / 2) with h0 | hs
  · refine ⟨fun _ _ => 0, fun _ _ _ _ => by show 0 < r; omega, fun M hM _ => ?_⟩
    have : M = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      have := (hM.edge e he).2
      rw [h0] at hm
      omega
    subst this
    simp only [card_empty]; omega
  · refine ⟨col ((n - 1) / 2), ?_, ?_⟩
    · intro u v _ hv
      have h1 : v / ((n - 1) / 2) < 2 * r + 3 := (Nat.div_lt_iff_lt_mul hs).2 (lt_of_lt_of_le hv hm)
      unfold col pat
      split_ifs <;> omega
    · rintro M hM ⟨k, hk⟩
      have hM' : NNMatching ((2 * r + 3) * ((n - 1) / 2)) M :=
        ⟨fun e he => ⟨(hM.edge e he).1, lt_of_lt_of_le (hM.edge e he).2 hm⟩, hM.disj, hM.nonnested⟩
      have := mono_bound r _ hr hs M hM' k hk
      omega

/-- Coloring for even sizes: `r` extra vertices in front, the `i`-th one monochromatic in color `i`. -/
def col' (r s u v : ℕ) : ℕ := if u < r then u else col s (u - r) (v - r)

theorem mono_bound' (r s : ℕ) (hr : 3 ≤ r) (hs : 0 < s) (M : Finset (ℕ × ℕ))
    (h : NNMatching ((2 * r + 3) * s + r) M) (k : ℕ) (hk : ∀ e ∈ M, col' r s e.1 e.2 = k) :
    M.card ≤ 2 * s + 1 := by
  -- at most one edge starts in front
  have hfront : (M.filter (fun e => e.1 < r)).card ≤ 1 := by
    rw [card_le_one]
    intro e he f hf
    obtain ⟨he, e1⟩ := mem_filter.1 he
    obtain ⟨hf, f1⟩ := mem_filter.1 hf
    by_contra hne
    have a := hk e he
    have b := hk f hf
    simp only [col', e1, f1, ite_true] at a b
    exact (h.disj e he f hf hne).1 (a.trans b.symm)
  -- the other edges live on the last `(2r+3)s` vertices
  set N := M.filter (fun e => ¬ e.1 < r) with hN
  have mem : ∀ e ∈ N, e ∈ M ∧ r ≤ e.1 := fun e he => by
    have := mem_filter.1 he
    exact ⟨this.1, not_lt.1 this.2⟩
  let g : ℕ × ℕ → ℕ × ℕ := fun e => (e.1 - r, e.2 - r)
  have ginj : Set.InjOn g (N : Set (ℕ × ℕ)) := by
    intro e he f hf hef
    have he' := mem e he
    have hf' := mem f hf
    have e2 := (h.edge e he'.1).1
    have f2 := (h.edge f hf'.1).1
    have h1 : e.1 - r = f.1 - r := congrArg Prod.fst hef
    have h2 : e.2 - r = f.2 - r := congrArg Prod.snd hef
    exact Prod.ext (by omega) (by omega)
  have hN' : NNMatching ((2 * r + 3) * s) (N.image g) := by
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      obtain ⟨e, hee, rfl⟩ := mem_image.1 he
      have he' := mem e hee
      have := h.edge e he'.1
      simp only [g]
      omega
    · intro e he f hf hne
      obtain ⟨e, hee, rfl⟩ := mem_image.1 he
      obtain ⟨f, hff, rfl⟩ := mem_image.1 hf
      have he' := mem e hee
      have hf' := mem f hff
      have hne' : e ≠ f := fun x => hne (by rw [x])
      have d := h.disj e he'.1 f hf'.1 hne'
      have e2 := (h.edge e he'.1).1
      have f2 := (h.edge f hf'.1).1
      simp only [g]
      omega
    · intro e he f hf
      obtain ⟨e, hee, rfl⟩ := mem_image.1 he
      obtain ⟨f, hff, rfl⟩ := mem_image.1 hf
      have he' := mem e hee
      have hf' := mem f hff
      have d := h.nonnested e he'.1 f hf'.1
      have e2 := (h.edge e he'.1).1
      have f2 := (h.edge f hf'.1).1
      simp only [g]
      omega
  have hb : (N.image g).card ≤ 2 * s := by
    refine mono_bound r s hr hs _ hN' k ?_
    intro e he
    obtain ⟨e, hee, rfl⟩ := mem_image.1 he
    have he' := mem e hee
    have := hk e he'.1
    simpa [col', g, not_lt.2 he'.2] using this
  rw [card_image_of_injOn ginj] at hb
  have h3 := card_filter_add_card_filter_not (s := M) (fun e : ℕ × ℕ => e.1 < r)
  have h4 : (M.filter (fun e => ¬ e.1 < r)).card ≤ 2 * s := by convert hb
  have h5 : M.card = (M.filter (fun e => e.1 < r)).card + (M.filter (fun e => ¬ e.1 < r)).card := by
    rw [← h3]
  omega

/-- **Even sizes.** For `r ≥ 3`, `s ≥ 1` and every `m ≤ (2r+3)s + r` there is an `r`-coloring of the ordered
complete graph on `m` vertices without a monochromatic non-nested matching of size `2s+2`. -/
theorem nonnested_ramsey_lower_even (r s m : ℕ) (hr : 3 ≤ r) (hs : 1 ≤ s)
    (hm : m ≤ (2 * r + 3) * s + r) :
    ∃ c : ℕ → ℕ → ℕ, (∀ u v, u < v → v < m → c u v < r) ∧
      ∀ M : Finset (ℕ × ℕ), NNMatching m M → (∃ k, ∀ e ∈ M, c e.1 e.2 = k) → M.card < 2 * s + 2 := by
  refine ⟨col' r s, ?_, ?_⟩
  · intro u v huv hv
    unfold col'
    split_ifs with hu
    · exact hu
    · have h1 : (v - r) / s < 2 * r + 3 := (Nat.div_lt_iff_lt_mul hs).2 (by omega)
      unfold col pat
      split_ifs <;> omega
  · rintro M hM ⟨k, hk⟩
    have hM' : NNMatching ((2 * r + 3) * s + r) M :=
      ⟨fun e he => ⟨(hM.edge e he).1, lt_of_lt_of_le (hM.edge e he).2 hm⟩, hM.disj, hM.nonnested⟩
    have := mono_bound' r s hr hs M hM' k hk
    omega

/-- **The gap is unbounded (linear).** For every `r ≥ 3` and every `g`, with `n = 2g+5`, there is an `r`-coloring
on `(r-1)(n-1) + 2n + g` vertices (that is, `g` more than the Cockayne–Lorimer number) without a monochromatic
non-nested matching of size `n`. -/
theorem gap_linear (r g : ℕ) (hr : 3 ≤ r) :
    ∃ c : ℕ → ℕ → ℕ, (∀ u v, u < v → v < (r - 1) * (2 * g + 5 - 1) + 2 * (2 * g + 5) + g → c u v < r) ∧
      ∀ M : Finset (ℕ × ℕ), NNMatching ((r - 1) * (2 * g + 5 - 1) + 2 * (2 * g + 5) + g) M →
        (∃ k, ∀ e ∈ M, c e.1 e.2 = k) → M.card < 2 * g + 5 := by
  apply nonnested_ramsey_lower r (2 * g + 5) _ hr (by omega)
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hr
  have h1 : (2 * g + 5 - 1) / 2 = g + 2 := by omega
  have h2 : 3 + q - 1 = q + 2 := by omega
  have h3 : 2 * g + 5 - 1 = 2 * g + 4 := by omega
  rw [h1, h2, h3]
  nlinarith

#print axioms nonnested_ramsey_lower
#print axioms nonnested_ramsey_lower_even
#print axioms gap_linear
