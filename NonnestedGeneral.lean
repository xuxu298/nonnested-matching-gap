import Mathlib

/-!
General lower bound for monochromatic non-nested matchings in ordered complete graphs:

  for `r ≥ 4` colors and `n ≥ 1` there is an `r`-coloring of the ordered complete graph on
  `(r+1)(n-1) + ⌊(r-3)n/(r-2)⌋` vertices without a monochromatic non-nested matching of size `n`.

Blocks from left to right, with `t = r-2`, `N = n-1`, `w = ⌈n/t⌉`:
`X` (size `N`), `P` (size `N-w`), `B_0,…,B_{t-1}` (size `N` each), `S_0,…,S_{t-1}` (size at most `w` each,
`n` vertices in all), `L` (size `N`).
-/

open Finset

structure NNMatching (m : ℕ) (M : Finset (ℕ × ℕ)) : Prop where
  edge : ∀ e ∈ M, e.1 < e.2 ∧ e.2 < m
  disj : ∀ e ∈ M, ∀ f ∈ M, e ≠ f → e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2
  nonnested : ∀ e ∈ M, ∀ f ∈ M, ¬ (e.1 < f.1 ∧ f.2 < e.2)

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

/-- If every edge meets `C`, the matching has at most `|C|` edges. -/
lemma meets {m : ℕ} {M : Finset (ℕ × ℕ)} (h : NNMatching m M) (C : Finset ℕ)
    (hC : ∀ e ∈ M, e.1 ∈ C ∨ e.2 ∈ C) : M.card ≤ C.card := by
  have h1 := count h (fun v => if v ∈ C then 2 else 0) (by
    intro e he
    rcases hC e he with h | h <;> simp [h])
  have h2 : ∑ v ∈ range m, (if v ∈ C then 2 else 0) ≤ 2 * C.card := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
    exact Nat.mul_le_mul_left 2 (card_le_card fun v hv => (mem_filter.1 hv).2)
  omega

/-- If every edge lies inside `D`, the matching has at most `|D|/2` edges. -/
lemma inside {m : ℕ} {M : Finset (ℕ × ℕ)} (h : NNMatching m M) (D : Finset ℕ)
    (hD : ∀ e ∈ M, e.1 ∈ D ∧ e.2 ∈ D) : 2 * M.card ≤ D.card := by
  have h1 := count h (fun v => if v ∈ D then 1 else 0) (by
    intro e he
    simp [hD e he])
  have h2 : ∑ v ∈ range m, (if v ∈ D then 1 else 0) ≤ D.card := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    exact card_le_card fun v hv => (mem_filter.1 hv).2
  omega

/-- The coloring. `a`, `z`, `y` are the first vertices of `B_0`, `S_0`, `L`. Colors `0..t-1` are the main
colors, `t` belongs to `X`, `t+1` belongs to `L`. -/
def gcol (t N w a z y u v : ℕ) : ℕ :=
  if u < N ∨ v < a then t
  else if y ≤ v ∨ z ≤ u then t + 1
  else if u < a then (if v < z then (v - a) / N else (v - z) / w)
  else if v < z then (u - a) / N
  else max ((u - a) / N) ((v - z) / w)

lemma div_eq_bounds {x c q : ℕ} (hc : 0 < c) (h : x / c = q) : q * c ≤ x ∧ x < q * c + c := by
  have h1 := Nat.div_add_mod x c
  have h2 := Nat.mod_lt x hc
  rw [h, mul_comm] at h1
  omega

theorem general_mono (t N w a z y : ℕ) (hN : 0 < N) (hw : N + 1 ≤ t * w) (hwN : w ≤ N)
    (ha : a + w = 2 * N) (hz : z = a + t * N) (hy : y = z + (N + 1)) (M : Finset (ℕ × ℕ))
    (h : NNMatching (y + N) M) (k : ℕ) (hk : ∀ e ∈ M, gcol t N w a z y e.1 e.2 = k) : M.card ≤ N := by
  have nn := h.nonnested
  have ed := h.edge
  -- position of an edge of a main color
  have key : ∀ u v, ¬ (u < N ∨ v < a) → ¬ (y ≤ v ∨ z ≤ u) → (a ≤ v → v < z → (v - a) / N < t) ∧
      (a ≤ u → (u - a) / N < t) ∧ (z ≤ v → 0 < w ∧ (v - z) / w < t) := by
    intro u v h1 h2
    push Not at h1 h2
    refine ⟨fun p q => (Nat.div_lt_iff_lt_mul hN).2 (by omega),
      fun p => (Nat.div_lt_iff_lt_mul hN).2 (by omega), fun p => ?_⟩
    have hw0 : 0 < w := by
      rcases Nat.eq_zero_or_pos w with h0 | h0
      · subst h0; simp at hw
      · exact h0
    exact ⟨hw0, (Nat.div_lt_iff_lt_mul hw0).2 (by omega)⟩
  rcases lt_trichotomy k t with hkt | hkt | hkt
  · -- a main color
    have main : ∀ e ∈ M, N ≤ e.1 ∧ a ≤ e.2 ∧ e.2 < y ∧ e.1 < z ∧
        ((e.1 < a ∧ e.2 < z ∧ (e.2 - a) / N = k) ∨ (e.1 < a ∧ z ≤ e.2 ∧ 0 < w ∧ (e.2 - z) / w = k) ∨
         (a ≤ e.1 ∧ e.2 < z ∧ (e.1 - a) / N = k) ∨
         (a ≤ e.1 ∧ z ≤ e.2 ∧ 0 < w ∧ max ((e.1 - a) / N) ((e.2 - z) / w) = k)) := by
      intro e he
      have hc := hk e he
      unfold gcol at hc
      split_ifs at hc with h1 h2 h3 h4 h4
      · omega
      · omega
      · push Not at h1 h2
        exact ⟨h1.1, h1.2, h2.1, h2.2, Or.inl ⟨h3, h4, hc⟩⟩
      · have := (key _ _ h1 h2).2.2 (not_lt.1 h4)
        push Not at h1 h2
        exact ⟨h1.1, h1.2, h2.1, h2.2, Or.inr (Or.inl ⟨h3, not_lt.1 h4, this.1, hc⟩)⟩
      · push Not at h1 h2
        exact ⟨h1.1, h1.2, h2.1, h2.2, Or.inr (Or.inr (Or.inl ⟨not_lt.1 h3, h4, hc⟩))⟩
      · have := (key _ _ h1 h2).2.2 (not_lt.1 h4)
        push Not at h1 h2
        exact ⟨h1.1, h1.2, h2.1, h2.2, Or.inr (Or.inr (Or.inr ⟨not_lt.1 h3, not_lt.1 h4, this.1, hc⟩))⟩
    by_cases hp : ∃ p ∈ M, p.1 < a + k * N ∧ z + k * w ≤ p.2
    · -- cover `P ∪ S_k`
      obtain ⟨p, hp, p1, p2⟩ := hp
      have hcard : (Ico N a ∪ Ico (z + k * w) (z + k * w + w)).card ≤ N := by
        refine (card_union_le _ _).trans ?_
        simp only [Nat.card_Ico]
        omega
      refine (meets h _ ?_).trans hcard
      intro e he
      obtain ⟨b1, b2, b3, b4, b5⟩ := main e he
      have n1 := nn p hp e he
      simp only [mem_union, mem_Ico]
      rcases b5 with ⟨c1, _⟩ | ⟨c1, _⟩ | ⟨c1, c2, c3⟩ | ⟨c1, c2, c4, c3⟩
      · left; left; omega
      · left; left; omega
      · have := div_eq_bounds hN c3
        exact absurd ⟨by omega, by omega⟩ n1
      · rcases max_cases ((e.1 - a) / N) ((e.2 - z) / w) with ⟨d1, d2⟩ | ⟨d1, d2⟩
        · rw [d1] at c3
          have g1 := div_eq_bounds hN c3
          by_cases g2 : (e.2 - z) / w = k
          · have := div_eq_bounds c4 g2
            right; right; omega
          · have g3 : (e.2 - z) / w < k := by omega
            have g4 := (Nat.div_lt_iff_lt_mul c4).1 g3
            exact absurd ⟨by omega, by omega⟩ n1
        · rw [d1] at c3
          have := div_eq_bounds c4 c3
          right; right; omega
    · -- cover `B_k`
      push Not at hp
      have hcard : (Ico (a + k * N) (a + k * N + N)).card ≤ N := by simp
      refine (meets h _ ?_).trans hcard
      intro e he
      obtain ⟨b1, b2, b3, b4, b5⟩ := main e he
      have n1 := hp e he
      simp only [mem_Ico]
      rcases b5 with ⟨c1, c2, c3⟩ | ⟨c1, c2, c4, c3⟩ | ⟨c1, c2, c3⟩ | ⟨c1, c2, c4, c3⟩
      · have := div_eq_bounds hN c3
        right; omega
      · have := div_eq_bounds c4 c3
        have := n1 (by omega)
        omega
      · have := div_eq_bounds hN c3
        left; omega
      · by_cases g : (e.1 - a) / N = k
        · have := div_eq_bounds hN g
          left; omega
        · have g1 : (e.1 - a) / N ≤ k := c3 ▸ le_max_left _ _
          have g2 : (e.1 - a) / N < k := by omega
          have g3 := (Nat.div_lt_iff_lt_mul hN).1 g2
          have g4 : (e.2 - z) / w = k := by
            rcases max_cases ((e.1 - a) / N) ((e.2 - z) / w) with ⟨d1, d2⟩ | ⟨d1, d2⟩ <;> omega
          have := div_eq_bounds c4 g4
          have := n1 (by omega)
          omega
  · -- the color of `X`
    have main : ∀ e ∈ M, e.1 < N ∨ e.2 < a := by
      intro e he
      by_contra h1
      have hc := hk e he
      have hq := key e.1 e.2 h1
      unfold gcol at hc
      rw [ite_eq_right h1] at hc
      split_ifs at hc with h2 h3 h4 h4
      · omega
      all_goals
        have hq := hq h2
        push Not at h1 h2
      · have := hq.1 h1.2 h4; omega
      · have := hq.2.2 (not_lt.1 h4); omega
      · have := hq.2.1 (not_lt.1 h3); omega
      · have g1 := hq.2.1 (not_lt.1 h3)
        have g2 := (hq.2.2 (not_lt.1 h4)).2
        have := max_lt g1 g2
        omega
    by_cases hp : ∃ p ∈ M, N ≤ p.1 ∧ p.2 < a
    · obtain ⟨p, hp, p1, p2⟩ := hp
      have := inside h (range a) (by
        intro e he
        have := main e he
        have := nn e he p hp
        have := ed e he
        simp only [mem_range]
        omega)
      rw [card_range] at this
      omega
    · push Not at hp
      have := meets h (range N) (by
        intro e he
        have := main e he
        have := hp e he
        simp only [mem_range]
        left
        by_contra hc
        have := this (by omega)
        omega)
      rwa [card_range] at this
  · -- the color of `L`
    have main : ∀ e ∈ M, ¬ (e.1 < N ∨ e.2 < a) ∧ (y ≤ e.2 ∨ z ≤ e.1) := by
      intro e he
      have hc := hk e he
      have hq := key e.1 e.2
      unfold gcol at hc
      split_ifs at hc with h1 h2 h3 h4 h4
      · omega
      · exact ⟨h1, h2⟩
      all_goals
        exfalso
        have hq := hq h1 h2
        push Not at h1 h2
      · have := hq.1 h1.2 h4; omega
      · have := hq.2.2 (not_lt.1 h4); omega
      · have := hq.2.1 (not_lt.1 h3); omega
      · have g1 := hq.2.1 (not_lt.1 h3)
        have g2 := (hq.2.2 (not_lt.1 h4)).2
        have := max_lt g1 g2
        omega
    by_cases hp : ∃ p ∈ M, z ≤ p.1 ∧ p.2 < y
    · obtain ⟨p, hp, p1, p2⟩ := hp
      have := inside h (Ico z (y + N)) (by
        intro e he
        have := main e he
        have := nn e he p hp
        have := ed e he
        simp only [mem_Ico]
        omega)
      rw [Nat.card_Ico] at this
      omega
    · push Not at hp
      have := meets h (Ico y (y + N)) (by
        intro e he
        have := main e he
        have := hp e he
        have := ed e he
        simp only [mem_Ico]
        right
        omega)
      rw [Nat.card_Ico] at this
      omega

/-- **Main theorem** (`S_0,…,S_{t-1}` have `N+1 = n` vertices in all). For `r ≥ 4`, `n ≥ 1` and
`m ≤ (r+1)(n-1) + ⌊(r-3)n/(r-2)⌋` there is a good `r`-coloring on `m` vertices. -/
theorem nonnested_ramsey_lower_general (r n m : ℕ) (hr : 4 ≤ r) (hn : 1 ≤ n)
    (hm : m ≤ (r + 1) * (n - 1) + ((r - 3) * n) / (r - 2)) :
    ∃ c : ℕ → ℕ → ℕ, (∀ u v, u < v → v < m → c u v < r) ∧
      ∀ M : Finset (ℕ × ℕ), NNMatching m M → (∃ k, ∀ e ∈ M, c e.1 e.2 = k) → M.card < n := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hr
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le hn
  have e1 : 1 + N - 1 = N := by omega
  have e2 : 4 + q - 2 = q + 2 := by omega
  have e3 : 4 + q - 3 = q + 1 := by omega
  simp only [e1, e2, e3] at hm
  rcases Nat.eq_zero_or_pos N with h0 | hN
  · subst h0
    have hz : (q + 1) * (1 + 0) / (q + 2) = 0 := Nat.div_eq_of_lt (by omega)
    rw [hz] at hm
    have hm0 : m = 0 := by simpa using hm
    refine ⟨fun _ _ => 0, fun _ _ _ _ => by show 0 < 4 + q; omega, fun M hM _ => ?_⟩
    have : M = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      have := (hM.edge e he).2
      omega
    subst this
    simp only [card_empty]; omega
  · -- `w = ⌈(N+1)/(q+2)⌉ = (N+1) - ⌊(q+1)(N+1)/(q+2)⌋`
    set d := (q + 1) * (1 + N) / (q + 2) with hd
    have d1 : (q + 2) * d ≤ (q + 1) * (1 + N) := Nat.mul_div_le _ _
    have d2 : (q + 1) * (1 + N) < (q + 2) * d + (q + 2) := by
      have := Nat.lt_mul_div_succ ((q + 1) * (1 + N)) (show 0 < q + 2 by omega)
      rw [← hd] at this
      linarith [this, mul_add (q + 2) d 1]
    clear_value d
    have d3 : d ≤ N := by
      by_contra hc
      have : (q + 2) * (N + 1) ≤ (q + 2) * d := Nat.mul_le_mul_left _ (by omega)
      nlinarith
    have d4 : 1 ≤ d := by
      by_contra hc
      have : d = 0 := by omega
      rw [this] at d2
      nlinarith
    obtain ⟨w, hwd⟩ : ∃ w, w + d = N + 1 := ⟨N + 1 - d, by omega⟩
    have hw : N + 1 ≤ (q + 2) * w := by nlinarith
    have hwN : w ≤ N := by omega
    have hw0 : 0 < w := by omega
    have hm' : m ≤ 2 * N - w + (q + 2) * N + (N + 1) + N := by
      have x1 : (4 + q + 1) * N = 3 * N + (q + 2) * N := by ring
      have x2 : m ≤ (4 + q + 1) * N + d := hm
      rw [x1] at x2
      omega
    refine ⟨gcol (q + 2) N w (2 * N - w) (2 * N - w + (q + 2) * N)
      (2 * N - w + (q + 2) * N + (N + 1)), ?_, ?_⟩
    · intro u v huv hv
      unfold gcol
      split_ifs with h1 h2 h3 h4 h4
      · omega
      · omega
      all_goals push Not at h1 h2
      · have := (Nat.div_lt_iff_lt_mul (x := v - (2 * N - w)) (y := q + 2) hN).2 (by omega)
        omega
      · have := (Nat.div_lt_iff_lt_mul (x := v - (2 * N - w + (q + 2) * N)) (y := q + 2) hw0).2 (by omega)
        omega
      · have := (Nat.div_lt_iff_lt_mul (x := u - (2 * N - w)) (y := q + 2) hN).2 (by omega)
        omega
      · have g1 := (Nat.div_lt_iff_lt_mul (x := v - (2 * N - w + (q + 2) * N)) (y := q + 2) hw0).2 (by omega)
        have g2 := (Nat.div_lt_iff_lt_mul (x := u - (2 * N - w)) (y := q + 2) hN).2 (by omega)
        have := max_lt g2 g1
        omega
    · rintro M hM ⟨k, hk⟩
      have hM' : NNMatching (2 * N - w + (q + 2) * N + (N + 1) + N) M :=
        ⟨fun e he => ⟨(hM.edge e he).1, lt_of_lt_of_le (hM.edge e he).2 hm'⟩, hM.disj, hM.nonnested⟩
      have := general_mono (q + 2) N w _ _ _ hN hw hwN (by omega) rfl rfl M hM' k hk
      omega

#print axioms nonnested_ramsey_lower_general
