import Mathlib

/-!
Lower bound for monochromatic nonnested matchings in ordered complete graphs:

  for `r ≥ 2` colors and `n ≥ 1` there is an `r`-coloring of the ordered complete graph on
  `(r-1)(n-1) + 2n + ⌊(r-2)(n-1)/(r-1)⌋ - 1` vertices without a monochromatic nonnested
  matching of size `n`.

For `r = 2` this has `3n-2` vertices, which gives the known bound `R ≥ 3n-1`; the coloring in `two_colors`
has only the blocks `Q` (size `n-1`), `S'` (size `n`) and `L` (size `n-1`). For `r ≥ 3` the blocks are, from
left to right, with `N = n-1`, `t = r-1`, `w = ⌈N/t⌉`, `q = max(0, n-(t-1)w)`:
`X` (size `N-q`), `P` (size `N-w`), `Q` (size `q`), `B_0,…,B_{t-2}` (size `N` each), `S'` (size `q`),
`S_0,…,S_{t-2}` (size at most `w` each; `S'` and the `S_j` have `n` vertices in all), `L` (size `N`).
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

/-- The coloring. `b`, `c`, `a`, `z`, `y` are the first vertices of `P`, `Q`, `B_0`, `S'`, `L`; here `s = t-1`
is the number of main colors `0..s-1`. Color `s` belongs to `X`, color `s+1` belongs to `L`. -/
def gcol (s N w q b c a z y u v : ℕ) : ℕ :=
  if u < b ∨ v < a ∨ (u < a ∧ z ≤ v ∧ v < z + q) ∨ (c ≤ u ∧ u < a ∧ v < z) then s
  else if y ≤ v ∨ z ≤ u then s + 1
  else if u < a then (if v < z then (v - a) / N else (v - (z + q)) / w)
  else if v < z + q then (u - a) / N
  else max ((u - a) / N) ((v - (z + q)) / w)

lemma div_eq_bounds {x c q : ℕ} (hc : 0 < c) (h : x / c = q) : q * c ≤ x ∧ x < q * c + c := by
  have h1 := Nat.div_add_mod x c
  have h2 := Nat.mod_lt x hc
  rw [h, mul_comm] at h1
  omega

theorem mono_le (s N w q b c a z y : ℕ) (hN : 0 < N) (hw0 : 0 < w) (hw : N + 1 ≤ q + s * w)
    (hwN : w ≤ N) (hq : q ≤ w + 1) (hb : b + q = N) (hc : c + w = b + N) (ha : a = c + q)
    (hz : z = a + s * N) (hy : y = z + (N + 1)) (M : Finset (ℕ × ℕ))
    (h : NNMatching (y + N) M) (k : ℕ) (hk : ∀ e ∈ M, gcol s N w q b c a z y e.1 e.2 = k) :
    M.card ≤ N := by
  have nn := h.nonnested
  have ed := h.edge
  -- the index of a main color is less than `s`
  have kB : ∀ u, a ≤ u → u < z → (u - a) / N < s := fun u p p' =>
    (Nat.div_lt_iff_lt_mul hN).2 (by omega)
  have kS : ∀ v, z + q ≤ v → v < y → (v - (z + q)) / w < s := fun v p p' =>
    (Nat.div_lt_iff_lt_mul hw0).2 (by omega)
  rcases lt_trichotomy k s with hkt | hkt | hkt
  · -- a main color
    have main : ∀ e ∈ M, b ≤ e.1 ∧ a ≤ e.2 ∧ e.2 < y ∧ e.1 < z ∧
        ((e.1 < c ∧ e.2 < z ∧ (e.2 - a) / N = k) ∨
         (e.1 < a ∧ z + q ≤ e.2 ∧ (e.2 - (z + q)) / w = k) ∨
         (a ≤ e.1 ∧ e.2 < z + q ∧ (e.1 - a) / N = k) ∨
         (a ≤ e.1 ∧ z + q ≤ e.2 ∧ max ((e.1 - a) / N) ((e.2 - (z + q)) / w) = k)) := by
      intro e he
      have hc' := hk e he
      unfold gcol at hc'
      split_ifs at hc' with h1 h2 h3 h4 h4
      · omega
      · omega
      · exact ⟨by omega, by omega, by omega, by omega, Or.inl ⟨by omega, h4, hc'⟩⟩
      · exact ⟨by omega, by omega, by omega, by omega, Or.inr (Or.inl ⟨h3, by omega, hc'⟩)⟩
      · exact ⟨by omega, by omega, by omega, by omega, Or.inr (Or.inr (Or.inl ⟨by omega, h4, hc'⟩))⟩
      · exact ⟨by omega, by omega, by omega, by omega, Or.inr (Or.inr (Or.inr ⟨by omega, by omega, hc'⟩))⟩
    by_cases hp : ∃ p ∈ M, p.1 < a + k * N ∧ z + q + k * w ≤ p.2
    · -- cover `P ∪ S_k`
      obtain ⟨p, hp, p1, p2⟩ := hp
      have hcard : (Ico b c ∪ Ico (z + q + k * w) (z + q + k * w + w)).card ≤ N := by
        refine (card_union_le _ _).trans ?_
        simp only [Nat.card_Ico]
        omega
      refine (meets h _ ?_).trans hcard
      intro e he
      obtain ⟨b1, b2, b3, b4, b5⟩ := main e he
      have n1 := nn p hp e he
      simp only [mem_union, mem_Ico]
      rcases b5 with ⟨c1, _⟩ | ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩
      · left; left; omega
      · have := div_eq_bounds hw0 c3
        right; right; omega
      · have := div_eq_bounds hN c3
        exact absurd ⟨by omega, by omega⟩ n1
      · by_cases g2 : (e.2 - (z + q)) / w = k
        · have := div_eq_bounds hw0 g2
          right; right; omega
        · have g0 : (e.2 - (z + q)) / w ≤ k := c3 ▸ le_max_right _ _
          have g3 : (e.2 - (z + q)) / w < k := by omega
          have g4 := (Nat.div_lt_iff_lt_mul hw0).1 g3
          have g5 : (e.1 - a) / N = k := by
            rcases max_cases ((e.1 - a) / N) ((e.2 - (z + q)) / w) with ⟨d1, d2⟩ | ⟨d1, d2⟩ <;> omega
          have := div_eq_bounds hN g5
          exact absurd ⟨by omega, by omega⟩ n1
    · -- cover `B_k`
      push Not at hp
      have hcard : (Ico (a + k * N) (a + k * N + N)).card ≤ N := by simp
      refine (meets h _ ?_).trans hcard
      intro e he
      obtain ⟨b1, b2, b3, b4, b5⟩ := main e he
      have n1 := hp e he
      simp only [mem_Ico]
      rcases b5 with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩
      · have := div_eq_bounds hN c3
        right; omega
      · have := div_eq_bounds hw0 c3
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
          have g4 : (e.2 - (z + q)) / w = k := by
            rcases max_cases ((e.1 - a) / N) ((e.2 - (z + q)) / w) with ⟨d1, d2⟩ | ⟨d1, d2⟩ <;> omega
          have := div_eq_bounds hw0 g4
          have := n1 (by omega)
          omega
  · -- the color of `X`
    have main : ∀ e ∈ M, e.1 < b ∨ e.2 < a ∨ (e.1 < a ∧ z ≤ e.2 ∧ e.2 < z + q) ∨
        (c ≤ e.1 ∧ e.1 < a ∧ e.2 < z) := by
      intro e he
      by_contra h1
      have hc' := hk e he
      unfold gcol at hc'
      rw [ite_eq_right h1] at hc'
      split_ifs at hc' with h2 h3 h4 h4
      · omega
      · have := kB e.2 (by omega) h4; omega
      · have := kS e.2 (by omega) (by omega); omega
      · have := kB e.1 (by omega) (by omega); omega
      · have := max_lt (kB e.1 (by omega) (by omega)) (kS e.2 (by omega) (by omega)); omega
    by_cases hp : ∃ p ∈ M, b ≤ p.1 ∧ p.2 < a
    · obtain ⟨p, hp, p1, p2⟩ := hp
      by_cases hp' : ∃ p ∈ M, c ≤ p.1 ∧ p.1 < a ∧ a ≤ p.2 ∧ p.2 < z
      · -- an edge inside `P ∪ Q` and an edge from `Q` to some `B_j`: half weight on `X ∪ P`, full on `Q`
        obtain ⟨p', hp', q1, q2, q3, q4⟩ := hp'
        have h1 := count h (fun v => (if v ∈ range a then 1 else 0) + (if v ∈ Ico c a then 1 else 0)) (by
          intro e he
          have := main e he
          have := nn e he p hp
          have := nn e he p' hp'
          have := ed e he
          simp only [mem_range, mem_Ico]
          split_ifs <;> omega)
        rw [sum_add_distrib] at h1
        have g : ∀ D : Finset ℕ, ∑ v ∈ range (y + N), (if v ∈ D then 1 else 0) ≤ D.card := by
          intro D
          rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
          exact card_le_card fun v hv => (mem_filter.1 hv).2
        have g1 := g (range a)
        have g2 := g (Ico c a)
        rw [card_range] at g1
        rw [Nat.card_Ico] at g2
        omega
      · -- everything lies inside `X ∪ P ∪ Q ∪ S'`
        push Not at hp'
        have h1 := inside h (range a ∪ Ico z (z + q)) (by
          intro e he
          have := main e he
          have := nn e he p hp
          have := ed e he
          have := hp' e he
          simp only [mem_union, mem_range, mem_Ico]
          omega)
        have h2 := card_union_le (range a) (Ico z (z + q))
        rw [card_range, Nat.card_Ico] at h2
        omega
    · push Not at hp
      by_cases hp' : ∃ p ∈ M, c ≤ p.1 ∧ p.1 < a ∧ a ≤ p.2 ∧ p.2 < z
      · -- cover `X ∪ Q`
        obtain ⟨p', hp', q1, q2, q3, q4⟩ := hp'
        have h1 := meets h (range b ∪ Ico c a) (by
          intro e he
          have := main e he
          have := hp e he
          have := nn e he p' hp'
          have := ed e he
          simp only [mem_union, mem_range, mem_Ico]
          omega)
        have h2 := card_union_le (range b) (Ico c a)
        rw [card_range, Nat.card_Ico] at h2
        omega
      · -- cover `X ∪ S'`
        push Not at hp'
        have h1 := meets h (range b ∪ Ico z (z + q)) (by
          intro e he
          have := main e he
          have := hp e he
          have := hp' e he
          have := ed e he
          simp only [mem_union, mem_range, mem_Ico]
          omega)
        have h2 := card_union_le (range b) (Ico z (z + q))
        rw [card_range, Nat.card_Ico] at h2
        omega
  · -- the color of `L`
    have main : ∀ e ∈ M, b ≤ e.1 ∧ (y ≤ e.2 ∨ z ≤ e.1) := by
      intro e he
      have hc' := hk e he
      unfold gcol at hc'
      split_ifs at hc' with h1 h2 h3 h4 h4
      · omega
      · exact ⟨by omega, h2⟩
      · have := kB e.2 (by omega) h4; omega
      · have := kS e.2 (by omega) (by omega); omega
      · have := kB e.1 (by omega) (by omega); omega
      · have := max_lt (kB e.1 (by omega) (by omega)) (kS e.2 (by omega) (by omega)); omega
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

/-- The main theorem for `r ≥ 3`. -/
theorem three_or_more_colors (r n m : ℕ) (hr : 3 ≤ r) (hn : 1 ≤ n)
    (hm : m < (r - 1) * (n - 1) + 2 * n + ((r - 2) * (n - 1)) / (r - 1)) :
    ∃ c : ℕ → ℕ → ℕ, (∀ u v, u < v → v < m → c u v < r) ∧
      ∀ M : Finset (ℕ × ℕ), NNMatching m M → (∃ k, ∀ e ∈ M, c e.1 e.2 = k) → M.card < n := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hr
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le hn
  have e1 : 1 + N - 1 = N := by omega
  have e2 : 3 + p - 1 = p + 2 := by omega
  have e3 : 3 + p - 2 = p + 1 := by omega
  simp only [e1, e2, e3] at hm
  rcases Nat.eq_zero_or_pos N with h0 | hN
  · subst h0
    simp only [Nat.mul_zero, Nat.zero_div] at hm
    refine ⟨fun _ _ => 0, fun _ _ _ _ => by show 0 < 3 + p; omega, fun M hM _ => ?_⟩
    have : M = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      have := hM.edge e he
      omega
    subst this
    simp
  · -- `w = ⌈N/(p+2)⌉ = N - ⌊(p+1)N/(p+2)⌋`
    set d := (p + 1) * N / (p + 2) with hd
    have d1 : (p + 2) * d ≤ (p + 1) * N := Nat.mul_div_le _ _
    have d2 : (p + 1) * N < (p + 2) * d + (p + 2) := by
      have := Nat.lt_mul_div_succ ((p + 1) * N) (show 0 < p + 2 by omega)
      rw [← hd] at this
      linarith [this, mul_add (p + 2) d 1]
    clear_value d
    have d3 : d < N := by
      by_contra hc
      have : (p + 2) * N ≤ (p + 2) * d := Nat.mul_le_mul_left _ (by omega)
      nlinarith
    obtain ⟨w, hwd⟩ : ∃ w, w + d = N := ⟨N - d, by omega⟩
    have hw0 : 0 < w := by omega
    have hw : N ≤ (p + 2) * w := by subst hwd; nlinarith
    obtain ⟨W, hW⟩ : ∃ W, W = (p + 1) * w := ⟨_, rfl⟩
    have hW1 : N ≤ W + w := by rw [hW]; linarith [hw, add_mul (p + 1) 1 w]
    have hW2 : w ≤ W := by rw [hW]; nlinarith
    obtain ⟨q, hq⟩ : ∃ q, q = N + 1 - W := ⟨_, rfl⟩
    have hm' : m ≤ 2 * N - w + (p + 1) * N + (N + 1) + N := by
      have x1 : (p + 2) * N = N + (p + 1) * N := by ring
      rw [x1] at hm
      omega
    refine ⟨gcol (p + 1) N w q (N - q) (2 * N - q - w) (2 * N - w) (2 * N - w + (p + 1) * N)
      (2 * N - w + (p + 1) * N + (N + 1)), ?_, ?_⟩
    · intro u v huv hv
      have kB : ∀ u, 2 * N - w ≤ u → u < 2 * N - w + (p + 1) * N → (u - (2 * N - w)) / N < p + 1 :=
        fun u _ _ => (Nat.div_lt_iff_lt_mul hN).2 (by omega)
      have kS : ∀ v, 2 * N - w + (p + 1) * N + q ≤ v → v < 2 * N - w + (p + 1) * N + (N + 1) →
          (v - (2 * N - w + (p + 1) * N + q)) / w < p + 1 :=
        fun v _ _ => (Nat.div_lt_iff_lt_mul hw0).2 (by rw [← hW]; omega)
      unfold gcol
      split_ifs with h1 h2 h3 h4 h4
      · omega
      · omega
      · have := kB v (by omega) h4; omega
      · have := kS v (by omega) (by omega); omega
      · have := kB u (by omega) (by omega); omega
      · have := max_lt (kB u (by omega) (by omega)) (kS v (by omega) (by omega)); omega
    · rintro M hM ⟨k, hk⟩
      have hM' : NNMatching (2 * N - w + (p + 1) * N + (N + 1) + N) M :=
        ⟨fun e he => ⟨(hM.edge e he).1, lt_of_lt_of_le (hM.edge e he).2 hm'⟩, hM.disj, hM.nonnested⟩
      have := mono_le (p + 1) N w q (N - q) (2 * N - q - w) (2 * N - w) _ _ hN hw0 (by rw [← hW]; omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) rfl rfl M hM' k hk
      omega

/-- The main theorem for `r = 2` (a known bound). -/
theorem two_colors (n m : ℕ) (hn : 1 ≤ n) (hm : m < 3 * n - 1) :
    ∃ c : ℕ → ℕ → ℕ, (∀ u v, u < v → v < m → c u v < 2) ∧
      ∀ M : Finset (ℕ × ℕ), NNMatching m M → (∃ k, ∀ e ∈ M, c e.1 e.2 = k) → M.card < n := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le hn
  refine ⟨fun u v => if u < N ∧ v < 2 * N + 1 then 0 else 1, fun u v _ _ => ?_, ?_⟩
  · show (if u < N ∧ v < 2 * N + 1 then 0 else 1) < 2
    split_ifs <;> omega
  · rintro M hM ⟨k, hk⟩
    have main : (∀ e ∈ M, e.1 < N ∧ e.2 < 2 * N + 1) ∨ (∀ e ∈ M, ¬ (e.1 < N ∧ e.2 < 2 * N + 1)) := by
      by_cases h0 : k = 0
      · left
        intro e he
        have h1 := hk e he
        by_contra h2
        simp only [ite_eq_right h2] at h1
        omega
      · right
        intro e he h2
        have h1 := hk e he
        simp only [ite_eq_left h2] at h1
        omega
    rcases main with main | main
    · have := inside hM (range (2 * N + 1)) (by
        intro e he
        have := main e he
        simp only [mem_range]
        omega)
      rw [card_range] at this
      omega
    · by_cases hp : ∃ p ∈ M, N ≤ p.1 ∧ p.2 < 2 * N + 1
      · obtain ⟨p, hp, p1, p2⟩ := hp
        have := inside hM (Ico N (3 * N + 1)) (by
          intro e he
          have := main e he
          have := hM.nonnested e he p hp
          have := hM.edge e he
          simp only [mem_Ico]
          omega)
        rw [Nat.card_Ico] at this
        omega
      · push Not at hp
        have := meets hM (Ico (2 * N + 1) (3 * N + 1)) (by
          intro e he
          have := main e he
          have := hp e he
          have := hM.edge e he
          simp only [mem_Ico]
          right
          omega)
        rw [Nat.card_Ico] at this
        omega

/-- **Main theorem.** Let `r ≥ 2`, `n ≥ 1`, and let `T = (r-1)(n-1) + 2n` be the Cockayne–Lorimer number.
On every number `m < T + ⌊(r-2)(n-1)/(r-1)⌋` of vertices there is an `r`-coloring without a monochromatic
nonnested matching of size `n`. -/
theorem nonnested_ramsey_lower (r n m : ℕ) (hr : 2 ≤ r) (hn : 1 ≤ n)
    (hm : m < (r - 1) * (n - 1) + 2 * n + ((r - 2) * (n - 1)) / (r - 1)) :
    ∃ c : ℕ → ℕ → ℕ, (∀ u v, u < v → v < m → c u v < r) ∧
      ∀ M : Finset (ℕ × ℕ), NNMatching m M → (∃ k, ∀ e ∈ M, c e.1 e.2 = k) → M.card < n := by
  rcases Nat.eq_or_lt_of_le hr with h2 | h3
  · subst h2
    simp only [Nat.sub_self, Nat.zero_mul, Nat.zero_div] at hm
    exact two_colors n m hn (by omega)
  · exact three_or_more_colors r n m h3 hn hm

#print axioms nonnested_ramsey_lower
