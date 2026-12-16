import Mathlib

/-!
# Summation over scales of the pairing bound

Pure real analysis: if `a_k ≤ A(3^k Σ_{j≤k+1} 3^j s_j 9^{−n} + T 9^{−n} + 9^k V 81^{−n})` for
`k < n`, then `Σ_{k<n} a_k^{1/2} b_k^{1/2}
≤ C (Σ_{j≤n} 3^{−(n−j)} s_j + 3^{−n}T + 9^{−n}V)^{1/2} (Σ_{k≤n} 3^{−(n−k)/2} b_k)^{1/2}`, by
Cauchy–Schwarz with the weights `3^{±(n−k)/2}` and geometric sums.
-/

open Finset

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- **A geometric sum with decreasing powers over an interval**: for `0 ≤ r < 1` and `b ≤ n + 1`,
`∑_{k ∈ [a, b)} r^(n-k) ≤ r^(n+1-b) / (1 - r)`; this is `geom_sum_Ico_le_of_lt_one` after the
reflection `k ↦ n - k`. -/
theorem sum_Ico_pow_sub_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {a b n : ℕ} (hb : b ≤ n + 1) :
    ∑ k ∈ Ico a b, r ^ (n - k) ≤ r ^ (n + 1 - b) / (1 - r) :=
  (Finset.sum_Ico_reflect (fun j => r ^ j) a hb).le.trans (geom_sum_Ico_le_of_lt_one hr0 hr1)

/-- **A geometric sum with increasing powers over an interval**: for `0 ≤ r < 1`,
`∑_{k ∈ [a, b)} r^(k-a) ≤ (1 - r)⁻¹`; this is `geom_sum_Ico_le_of_lt_one` after the shift
`k ↦ k - a`. -/
theorem sum_Ico_pow_sub_left_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (a b : ℕ) :
    ∑ k ∈ Ico a b, r ^ (k - a) ≤ (1 - r)⁻¹ := by
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_left]
  have h := geom_sum_Ico_le_of_lt_one (m := 0) (n := b - a) hr0 hr1
  rwa [← Finset.range_eq_Ico, pow_zero, one_div] at h

/-- A geometric sum with two ratios `x < y`: `∑_{k<n} x^(n-k) y^k ≤ y^n x / (y - x)`. -/
theorem sum_range_pow_sub_mul_pow_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (n : ℕ) :
    ∑ k ∈ range n, x ^ (n - k) * y ^ k ≤ y ^ n * (x / (y - x)) := by
  have hy : 0 < y := hx.trans_lt hxy
  have hr1 : x / y < 1 := (div_lt_one hy).2 hxy
  have h := sum_Ico_pow_sub_le (div_nonneg hx hy.le) hr1 (a := 0) (b := n) (n := n)
    (Nat.le_succ n)
  rw [← Finset.range_eq_Ico, Nat.add_sub_cancel_left, pow_one] at h
  calc ∑ k ∈ range n, x ^ (n - k) * y ^ k
      = y ^ n * ∑ k ∈ range n, (x / y) ^ (n - k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hyn : y ^ n = y ^ (n - k) * y ^ k := by
          rw [← pow_add, Nat.sub_add_cancel (Finset.mem_range.1 hk).le]
        rw [hyn, div_pow]
        field_simp
    _ ≤ y ^ n * ((x / y) / (1 - x / y)) := by gcongr
    _ = y ^ n * (x / (y - x)) := by
        field_simp

/-- Cauchy–Schwarz for a weighted sum of square roots. -/
theorem sum_sqrt_mul_sqrt_le_weighted (n : ℕ) (a b w : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k)
    (hb : ∀ k, 0 ≤ b k) (hw : ∀ k, 0 < w k) :
    ∑ k ∈ range n, Real.sqrt (a k) * Real.sqrt (b k) ≤
      Real.sqrt (∑ k ∈ range n, w k * a k) * Real.sqrt (∑ k ∈ range n, b k / w k) := by
  have key : ∀ k, Real.sqrt (a k) * Real.sqrt (b k) =
      Real.sqrt (w k * a k) * Real.sqrt (b k / w k) := by
    intro k
    rw [← Real.sqrt_mul (mul_nonneg (hw k).le (ha k)), ← Real.sqrt_mul (ha k)]
    congr 1
    field_simp [(hw k).ne']
  rw [Finset.sum_congr rfl fun k _ => key k]
  exact Real.sum_sqrt_mul_sqrt_le _ (fun k => mul_nonneg (hw k).le (ha k))
    (fun k => div_nonneg (hb k) (hw k).le)

/-- The sum of `r^(n-k) 3^k` over `k < n` is at most `3^n r / (3 - r)`. -/
theorem sum_range_pow_sub_mul_three_pow_le {r : ℝ} (hr : 0 < r) (hr3 : r < 3) (n : ℕ) :
    ∑ k ∈ range n, r ^ (n - k) * (3 : ℝ) ^ k ≤ (3 : ℝ) ^ n * (r / (3 - r)) :=
  sum_range_pow_sub_mul_pow_le hr.le hr3 n

/-- The sum of `r^(n-k) (3^k)^2` over `k < n` is at most `(3^n)^2 r / (3^2 - r)`. -/
theorem sum_range_pow_sub_mul_three_pow_sq_le {r : ℝ} (hr : 0 < r) (hr3 : r < 3) (n : ℕ) :
    ∑ k ∈ range n, r ^ (n - k) * ((3 : ℝ) ^ k) ^ 2 ≤ ((3 : ℝ) ^ n) ^ 2 * (r / (3 ^ 2 - r)) := by
  have h := sum_range_pow_sub_mul_pow_le (x := r) (y := (3 : ℝ) ^ 2) hr.le (by nlinarith) n
  simpa only [pow_right_comm _ 2 _] using h

/-- Summing the `3^j s_j` part: the sum over `k < n` of `r^(n-k) 3^k ∑_{j < k+2} 3^j s_j / 9^n`
is at most `r / (3 - r) ∑_{j ≤ n} s_j / 3^(n-j)`. -/
theorem sum_pow_mul_inner_sum_le {r : ℝ} (hr : 0 < r) (hr3 : r < 3) (n : ℕ) (s : ℕ → ℝ)
    (hs : ∀ k, 0 ≤ s k) :
    ∑ k ∈ range n, r ^ (n - k) *
        ((3 : ℝ) ^ k * ∑ j ∈ range (k + 2), (3 : ℝ) ^ j * s j / ((3 : ℝ) ^ n) ^ 2) ≤
      r / (3 - r) * ∑ j ∈ range (n + 1), s j / (3 : ℝ) ^ (n - j) := by
  set F : ℝ := ∑ j ∈ range (n + 1), (3 : ℝ) ^ j * s j / ((3 : ℝ) ^ n) ^ 2 with hF
  have hF0 : 0 ≤ F := sum_nonneg fun j _ => by have := hs j; positivity
  have hterm : ∀ k ∈ range n, r ^ (n - k) *
        ((3 : ℝ) ^ k * ∑ j ∈ range (k + 2), (3 : ℝ) ^ j * s j / ((3 : ℝ) ^ n) ^ 2) ≤
      (r ^ (n - k) * (3 : ℝ) ^ k) * F := by
    intro k hk
    have hk' := Finset.mem_range.1 hk
    have hsub : ∑ j ∈ range (k + 2), (3 : ℝ) ^ j * s j / ((3 : ℝ) ^ n) ^ 2 ≤ F :=
      Finset.sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
        fun j _ _ => by have := hs j; positivity
    calc r ^ (n - k) * ((3 : ℝ) ^ k * ∑ j ∈ range (k + 2), (3 : ℝ) ^ j * s j / ((3 : ℝ) ^ n) ^ 2)
        = (r ^ (n - k) * (3 : ℝ) ^ k) *
            ∑ j ∈ range (k + 2), (3 : ℝ) ^ j * s j / ((3 : ℝ) ^ n) ^ 2 := by ring
      _ ≤ (r ^ (n - k) * (3 : ℝ) ^ k) * F := by gcongr
  have hsum : (3 : ℝ) ^ n * F = ∑ j ∈ range (n + 1), s j / (3 : ℝ) ^ (n - j) := by
    rw [hF, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
    have hnj : n - j = m := by omega
    have h3 : (3 : ℝ) ^ n = 3 ^ j * 3 ^ m := by rw [← pow_add, ← hm]
    rw [hnj, h3]
    field_simp
  calc _ ≤ ∑ k ∈ range n, (r ^ (n - k) * (3 : ℝ) ^ k) * F := Finset.sum_le_sum hterm
    _ = (∑ k ∈ range n, r ^ (n - k) * (3 : ℝ) ^ k) * F := by rw [Finset.sum_mul]
    _ ≤ ((3 : ℝ) ^ n * (r / (3 - r))) * F := by
      gcongr
      exact sum_range_pow_sub_mul_three_pow_le hr hr3 n
    _ = r / (3 - r) * ((3 : ℝ) ^ n * F) := by ring
    _ = _ := by rw [hsum]

/-- Summing the `T` part: `∑_{k<n} r^(n-k) T / 9^n ≤ r / (3 - r) T / 3^n`. -/
theorem sum_pow_mul_const_le {r : ℝ} (hr : 0 < r) (hr3 : r < 3) (n : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    ∑ k ∈ range n, r ^ (n - k) * (T / ((3 : ℝ) ^ n) ^ 2) ≤ r / (3 - r) * (T / (3 : ℝ) ^ n) := by
  have hle : ∑ k ∈ range n, r ^ (n - k) ≤ ∑ k ∈ range n, r ^ (n - k) * (3 : ℝ) ^ k :=
    Finset.sum_le_sum fun k _ => by
      have : (1 : ℝ) ≤ 3 ^ k := one_le_pow₀ (by norm_num)
      have := pow_pos hr (n - k)
      nlinarith
  have hpos : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
  calc ∑ k ∈ range n, r ^ (n - k) * (T / ((3 : ℝ) ^ n) ^ 2)
      = (∑ k ∈ range n, r ^ (n - k)) * (T / ((3 : ℝ) ^ n) ^ 2) := by rw [Finset.sum_mul]
    _ ≤ ((3 : ℝ) ^ n * (r / (3 - r))) * (T / ((3 : ℝ) ^ n) ^ 2) := by
      gcongr
      exact hle.trans (sum_range_pow_sub_mul_three_pow_le hr hr3 n)
    _ = r / (3 - r) * (T / (3 : ℝ) ^ n) := by
      field_simp

/-- Summing the `V` part: `∑_{k<n} r^(n-k) (3^k)^2 V / 81^n ≤ r / (9 - r) V / 9^n`. -/
theorem sum_pow_mul_sq_le {r : ℝ} (hr : 0 < r) (hr3 : r < 3) (n : ℕ) {V : ℝ} (hV : 0 ≤ V) :
    ∑ k ∈ range n, r ^ (n - k) * (((3 : ℝ) ^ k) ^ 2 * V / ((3 : ℝ) ^ n) ^ 4) ≤
      r / (3 ^ 2 - r) * (V / ((3 : ℝ) ^ n) ^ 2) := by
  have hpos : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
  calc ∑ k ∈ range n, r ^ (n - k) * (((3 : ℝ) ^ k) ^ 2 * V / ((3 : ℝ) ^ n) ^ 4)
      = (∑ k ∈ range n, r ^ (n - k) * ((3 : ℝ) ^ k) ^ 2) * (V / ((3 : ℝ) ^ n) ^ 4) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
    _ ≤ (((3 : ℝ) ^ n) ^ 2 * (r / (3 ^ 2 - r))) * (V / ((3 : ℝ) ^ n) ^ 4) := by
      gcongr
      exact sum_range_pow_sub_mul_three_pow_sq_le hr hr3 n
    _ = r / (3 ^ 2 - r) * (V / ((3 : ℝ) ^ n) ^ 2) := by
      field_simp

/-- Summing the weighted hypothesis over scales `k < n` with the weights `r^(n-k)`. -/
theorem sum_pow_mul_le_scale_sums {r : ℝ} (hr : 0 < r) (hr3 : r < 3) {A : ℝ} (hA : 0 ≤ A)
    (n : ℕ) (a s : ℕ → ℝ) (T V : ℝ) (hs : ∀ k, 0 ≤ s k) (hT : 0 ≤ T) (hV : 0 ≤ V)
    (h : ∀ k < n, a k ≤ A * ((3 : ℝ) ^ k * ∑ j ∈ range (k + 2), (3 : ℝ) ^ j * s j /
          ((3 : ℝ) ^ n) ^ 2 + T / ((3 : ℝ) ^ n) ^ 2 + ((3 : ℝ) ^ k) ^ 2 * V / ((3 : ℝ) ^ n) ^ 4)) :
    ∑ k ∈ range n, r ^ (n - k) * a k ≤ A * (r / (3 - r) + r / (3 ^ 2 - r)) *
      (∑ j ∈ range (n + 1), s j / (3 : ℝ) ^ (n - j) + T / (3 : ℝ) ^ n +
        V / ((3 : ℝ) ^ n) ^ 2) := by
  have hK1 : 0 ≤ r / (3 - r) := div_nonneg hr.le (by linarith)
  have hK2 : 0 ≤ r / (3 ^ 2 - r) := div_nonneg hr.le (by nlinarith)
  have hXs : 0 ≤ ∑ j ∈ range (n + 1), s j / (3 : ℝ) ^ (n - j) :=
    sum_nonneg fun j _ => by have := hs j; positivity
  have hXT : 0 ≤ T / (3 : ℝ) ^ n := by positivity
  have hXV : 0 ≤ V / ((3 : ℝ) ^ n) ^ 2 := by positivity
  have hI := sum_pow_mul_inner_sum_le hr hr3 n s hs
  have hII := sum_pow_mul_const_le hr hr3 n hT
  have hIII := sum_pow_mul_sq_le hr hr3 n hV
  calc ∑ k ∈ range n, r ^ (n - k) * a k
      ≤ ∑ k ∈ range n, r ^ (n - k) * (A * ((3 : ℝ) ^ k * ∑ j ∈ range (k + 2),
          (3 : ℝ) ^ j * s j / ((3 : ℝ) ^ n) ^ 2 + T / ((3 : ℝ) ^ n) ^ 2 +
          ((3 : ℝ) ^ k) ^ 2 * V / ((3 : ℝ) ^ n) ^ 4)) :=
        Finset.sum_le_sum fun k hk =>
          mul_le_mul_of_nonneg_left (h k (Finset.mem_range.1 hk)) (pow_nonneg hr.le _)
    _ = A * (∑ k ∈ range n, r ^ (n - k) * ((3 : ℝ) ^ k * ∑ j ∈ range (k + 2),
          (3 : ℝ) ^ j * s j / ((3 : ℝ) ^ n) ^ 2) +
        ∑ k ∈ range n, r ^ (n - k) * (T / ((3 : ℝ) ^ n) ^ 2) +
        ∑ k ∈ range n, r ^ (n - k) * (((3 : ℝ) ^ k) ^ 2 * V / ((3 : ℝ) ^ n) ^ 4)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    _ ≤ A * (r / (3 - r) * ∑ j ∈ range (n + 1), s j / (3 : ℝ) ^ (n - j) +
        r / (3 - r) * (T / (3 : ℝ) ^ n) + r / (3 ^ 2 - r) * (V / ((3 : ℝ) ^ n) ^ 2)) := by
      gcongr
    _ ≤ A * ((r / (3 - r) + r / (3 ^ 2 - r)) *
        (∑ j ∈ range (n + 1), s j / (3 : ℝ) ^ (n - j) + T / (3 : ℝ) ^ n +
          V / ((3 : ℝ) ^ n) ^ 2)) := by
      apply mul_le_mul_of_nonneg_left _ hA
      nlinarith [mul_nonneg hK2 hXs, mul_nonneg hK2 hXT, mul_nonneg hK1 hXV]
    _ = _ := by ring

/-- **Summation over scales of the pairing bound**: if the block oscillations `a_k` of the cutoff
field at scales `k < n` satisfy `a_k ≤ A(3^k Σ_{j ≤ k+1} 3^j s_j / 9^n + T/9^n + 9^k V/81^n)`, then
`Σ_{k<n} a_k^{1/2} b_k^{1/2} ≤ C (Σ_{j≤n} 3^{−(n−j)} s_j + 3^{−n} T + 9^{−n} V)^{1/2}
(Σ_{k≤n} 3^{−(n−k)/2} b_k)^{1/2}` (Cauchy–Schwarz with the weights `3^{±(n−k)/2}` and three
geometric sums). -/
theorem exists_sum_sqrt_mul_sqrt_le_scale_sums :
    ∀ A : ℝ, 0 ≤ A → ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (a b s : ℕ → ℝ) (T V : ℝ),
      (∀ k, 0 ≤ a k) → (∀ k, 0 ≤ b k) → (∀ k, 0 ≤ s k) → 0 ≤ T → 0 ≤ V →
      (∀ k < n, a k ≤ A * ((3 : ℝ) ^ k * ∑ j ∈ range (k + 2), (3 : ℝ) ^ j * s j /
          ((3 : ℝ) ^ n) ^ 2 + T / ((3 : ℝ) ^ n) ^ 2 + ((3 : ℝ) ^ k) ^ 2 * V / ((3 : ℝ) ^ n) ^ 4)) →
      ∑ k ∈ range n, Real.sqrt (a k) * Real.sqrt (b k) ≤
        C * Real.sqrt (∑ j ∈ range (n + 1), s j / (3 : ℝ) ^ (n - j) + T / (3 : ℝ) ^ n +
            V / ((3 : ℝ) ^ n) ^ 2) *
          Real.sqrt (∑ k ∈ range (n + 1), b k / Real.sqrt 3 ^ (n - k)) := by
  intro A hA
  have hr0 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hr3 : Real.sqrt 3 < 3 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hK1 : 0 ≤ Real.sqrt 3 / (3 - Real.sqrt 3) := div_nonneg hr0.le (by linarith)
  have hK2 : 0 ≤ Real.sqrt 3 / (3 ^ 2 - Real.sqrt 3) := div_nonneg hr0.le (by nlinarith)
  have hM : 0 ≤ A * (Real.sqrt 3 / (3 - Real.sqrt 3) + Real.sqrt 3 / (3 ^ 2 - Real.sqrt 3)) :=
    mul_nonneg hA (add_nonneg hK1 hK2)
  refine ⟨Real.sqrt (A * (Real.sqrt 3 / (3 - Real.sqrt 3) + Real.sqrt 3 / (3 ^ 2 - Real.sqrt 3))),
    Real.sqrt_nonneg _, ?_⟩
  intro n a b s T V ha hb hs hT hV h
  have h1 := sum_sqrt_mul_sqrt_le_weighted n a b (fun k => Real.sqrt 3 ^ (n - k)) ha hb
    fun k => pow_pos hr0 _
  have h2 := sum_pow_mul_le_scale_sums hr0 hr3 hA n a s T V hs hT hV h
  have h3 : ∑ k ∈ range n, b k / Real.sqrt 3 ^ (n - k) ≤
      ∑ k ∈ range (n + 1), b k / Real.sqrt 3 ^ (n - k) :=
    Finset.sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ n))
      fun k _ _ => div_nonneg (hb k) (pow_nonneg hr0.le _)
  calc ∑ k ∈ range n, Real.sqrt (a k) * Real.sqrt (b k)
      ≤ Real.sqrt (∑ k ∈ range n, Real.sqrt 3 ^ (n - k) * a k) *
          Real.sqrt (∑ k ∈ range n, b k / Real.sqrt 3 ^ (n - k)) := h1
    _ ≤ Real.sqrt (A * (Real.sqrt 3 / (3 - Real.sqrt 3) + Real.sqrt 3 / (3 ^ 2 - Real.sqrt 3)) *
          (∑ j ∈ range (n + 1), s j / (3 : ℝ) ^ (n - j) + T / (3 : ℝ) ^ n +
            V / ((3 : ℝ) ^ n) ^ 2)) *
        Real.sqrt (∑ k ∈ range (n + 1), b k / Real.sqrt 3 ^ (n - k)) :=
      mul_le_mul (Real.sqrt_le_sqrt h2) (Real.sqrt_le_sqrt h3) (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _)
    _ = _ := by rw [Real.sqrt_mul hM]

end LatticeHC

end
