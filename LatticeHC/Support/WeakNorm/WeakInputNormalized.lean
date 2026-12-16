import LatticeHC.Support.WeakNorm.DeviationAbovePoly
import LatticeHC.Support.WeakNorm.DivCurlIntegrated
import LatticeHC.Support.WeakNorm.FluxMajorantNorm
import LatticeHC.Support.WeakNorm.GradMajorantNorm
import LatticeHC.Support.WeakNorm.Normalize
import LatticeHC.Support.WeakNorm.Maximal
import LatticeHC.Support.WeakNorm.ScaleSum

/-!
# The normalized clause of the weak-norm input

The estimate (e:weak-input) in the form of the second clause of `LatticeHC.Frozen.weak_norm_input`
with `κ₀ = 1/4`: for the conductances normalized at a scale `n₀ ≥ r_R` with `δ_{n₀} ≤ ε/M`,
`δ'_n ≤ C₂(Σ_{k=n₁}^n 3^{−(n−k)/4}(v'_k + δ'_k − δ'_n) + 3^{−(n−n₁)/4})` with
`n₁ = n₀ + ⌈C₁ log(2 + M)⌉` and `ε₀, C₁, C₂` depending on `d` only: the integrated div–curl
inequality, the normalized majorant bounds with polynomial remainders absorbed by the gap
`n₁ − n₀`, and the absorption of `δ'_n²`.
-/

open LatticeProb Matrix Finset MeasureTheory

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- `1 ≤ log 3`, since `e < 3`. -/
theorem one_le_log_three : (1 : ℝ) ≤ Real.log 3 := by
  have h := Real.exp_one_lt_d9
  have h3 : Real.exp 1 < 3 := by linarith
  exact ((Real.lt_log_iff_exp_lt (by norm_num)).2 h3).le

/-- **The scale `⌈C₁ log(2 + M)⌉` absorbs a polynomial in `M`**: if `12 P ≤ C₁` and `M ≥ 2`,
then `(3 M²)^P ≤ 3^{N/4}` with `N = ⌈C₁ log (2 + M)⌉`. -/
theorem three_mul_sq_pow_le_three_rpow_ceil {M C₁ : ℝ} {P : ℕ} (hM : 2 ≤ M)
    (hC₁ : 12 * (P : ℝ) ≤ C₁) :
    (3 * M ^ 2) ^ P ≤ (3 : ℝ) ^ ((1 / 4 : ℝ) * (⌈C₁ * Real.log (2 + M)⌉₊ : ℝ)) := by
  have hL : Real.log 3 ≤ Real.log (2 + M) := Real.log_le_log (by norm_num) (by linarith)
  have hL1 : 1 ≤ Real.log (2 + M) := one_le_log_three.trans hL
  have h3 : 3 * M ^ 2 ≤ (2 + M) ^ 3 := by nlinarith
  have h1 : (3 * M ^ 2) ^ P ≤ ((2 + M) ^ 3) ^ P := pow_le_pow_left₀ (by positivity) h3 P
  have h2 : ((2 + M) ^ 3) ^ P = Real.exp (((3 * P : ℕ) : ℝ) * Real.log (2 + M)) := by
    rw [← pow_mul, Real.exp_nat_mul, Real.exp_log (by positivity)]
  rw [Real.rpow_def_of_pos (by norm_num)]
  refine h1.trans (h2.le.trans (Real.exp_le_exp.2 ?_))
  have hN : C₁ * Real.log (2 + M) ≤ (⌈C₁ * Real.log (2 + M)⌉₊ : ℝ) := Nat.le_ceil _
  have hx : 0 ≤ (1 / 4 : ℝ) * (⌈C₁ * Real.log (2 + M)⌉₊ : ℝ) := by positivity
  have h4 : ((3 * P : ℕ) : ℝ) * Real.log (2 + M) ≤
      (1 / 4 : ℝ) * (⌈C₁ * Real.log (2 + M)⌉₊ : ℝ) := by
    push_cast
    nlinarith
  nlinarith [one_le_log_three]

/-- The remainder with exponent `κ ≥ 1/4` from the scale `n₀` is at most the remainder from the
scale `n₀ + N` with exponent `1/4`, when the factor `X` is at most `3^{N/4}`. -/
theorem mul_rpow_le_of_le_three_rpow {X κ : ℝ} {N n₀ n : ℕ} (hXN : X ≤ (3 : ℝ) ^ ((1 / 4 : ℝ) * N))
    (hκ : 1 / 4 ≤ κ) (hn : n₀ + N ≤ n) :
    X * (3 : ℝ) ^ (-(κ * ((n : ℝ) - n₀))) ≤
      (3 : ℝ) ^ (-((1 / 4 : ℝ) * ((n : ℝ) - ((n₀ + N : ℕ) : ℝ)))) := by
  have hnn : (0 : ℝ) ≤ (n : ℝ) - n₀ := by
    have : (n₀ : ℝ) ≤ n := by exact_mod_cast (by omega : n₀ ≤ n)
    linarith
  have h1 : (3 : ℝ) ^ (-(κ * ((n : ℝ) - n₀))) ≤ (3 : ℝ) ^ (-((1 / 4 : ℝ) * ((n : ℝ) - n₀))) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  calc X * (3 : ℝ) ^ (-(κ * ((n : ℝ) - n₀)))
      ≤ (3 : ℝ) ^ ((1 / 4 : ℝ) * N) * (3 : ℝ) ^ (-((1 / 4 : ℝ) * ((n : ℝ) - n₀))) :=
        mul_le_mul hXN h1 (by positivity) (by positivity)
    _ = _ := by
        rw [← Real.rpow_add (by norm_num)]
        congr 1
        push_cast
        ring

/-- The normalization scale: if `σ² = a b`, `δ = a − b⁻¹ ∈ [0, ε/M]`, `b ≤ M`, `ε ≤ 1`, then
`1 ≤ σ ≤ 2` and `σ − σ⁻¹ ≤ ε`. -/
theorem normalized_scale_bounds {a b M ε σ : ℝ} (hM : 0 < M) (hb : 0 < b) (hbM : b ≤ M)
    (hδ0 : 0 ≤ a - b⁻¹) (hδε : a - b⁻¹ ≤ ε / M) (hε1 : ε ≤ 1) (hσ : 0 < σ)
    (hσ2 : σ ^ 2 = a * b) : 1 ≤ σ ∧ σ ≤ 2 ∧ σ - σ⁻¹ ≤ ε := by
  have hε0 : 0 ≤ ε := by
    have : 0 ≤ ε / M := hδ0.trans hδε
    exact (div_nonneg_iff.1 this).elim (fun h => h.1) fun h => absurd h.2 (not_le.2 hM)
  have hab : a * b = (a - b⁻¹) * b + 1 := by
    field_simp
    ring
  have hδb : (a - b⁻¹) * b ≤ ε := by
    calc (a - b⁻¹) * b ≤ (ε / M) * M := mul_le_mul hδε hbM hb.le (hδ0.trans hδε)
      _ = ε := by field_simp
  have hδb0 : 0 ≤ (a - b⁻¹) * b := mul_nonneg hδ0 hb.le
  have hs1 : 1 ≤ σ := by
    by_contra h
    have h' := not_le.1 h
    nlinarith
  have hs2 : σ ≤ 2 := by nlinarith
  refine ⟨hs1, hs2, ?_⟩
  have h1 : σ - σ⁻¹ = (σ ^ 2 - 1) / σ := by
    field_simp
  rw [h1]
  have h2 : (σ ^ 2 - 1) / σ ≤ σ ^ 2 - 1 := div_le_self (by nlinarith) hs1
  linarith

/-- The coarse gap `(a_k − a_n) + (b_k − b_n)/b_n²` of the div–curl inequality is nonnegative and
at most `4 (δ_k − δ_n)`, `δ = a − b⁻¹`, for antitone means with `b_n ≥ 1/2`, `b_k ≤ 2`. -/
theorem divCurl_gap_le_four_mul {ak an bk bn : ℝ} (hbn : 1 / 2 ≤ bn) (hbk : bk ≤ 2)
    (hb : bn ≤ bk) (ha : an ≤ ak) :
    0 ≤ ak - an + (bk - bn) / bn ^ 2 ∧
      ak - an + (bk - bn) / bn ^ 2 ≤ 4 * (ak - bk⁻¹ - (an - bn⁻¹)) := by
  have hbn0 : 0 < bn := by linarith
  have hbk0 : 0 < bk := by linarith
  have hD : ak - bk⁻¹ - (an - bn⁻¹) = (ak - an) + (bk - bn) / (bk * bn) := by
    field_simp
    ring
  have h1 : (bk - bn) / bn ^ 2 ≤ 4 * ((bk - bn) / (bk * bn)) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have h4 : 0 ≤ (bk - bn) * bn := mul_nonneg (by linarith) hbn0.le
    nlinarith [mul_le_mul_of_nonneg_left (by linarith : bk ≤ 4 * bn) h4]
  have h2 : 0 ≤ (bk - bn) / (bk * bn) := div_nonneg (by linarith) (by positivity)
  refine ⟨add_nonneg (by linarith) (div_nonneg (by linarith) (by positivity)), ?_⟩
  rw [hD]
  linarith

/-- **From the integrated div–curl bound to a real bound**: if `ofReal z ≤ ofReal C X^{1/2}
Y^{1/2}`, `X ≤ ofReal x` and `Y ≤ ofReal y`, then `z ≤ (C/2)(x + y)`. -/
theorem le_half_mul_add_of_ofReal_le_sqrt_mul {z C x y : ℝ} {X Y : ENNReal} (hC : 0 ≤ C)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hX : X ≤ ENNReal.ofReal x) (hY : Y ≤ ENNReal.ofReal y)
    (h : ENNReal.ofReal z ≤ ENNReal.ofReal C * X ^ (1 / 2 : ℝ) * Y ^ (1 / 2 : ℝ)) :
    z ≤ C / 2 * (x + y) := by
  have hX' : X ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal x ^ (1 / 2 : ℝ) :=
    ENNReal.rpow_le_rpow hX (by norm_num)
  have hY' : Y ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal y ^ (1 / 2 : ℝ) :=
    ENNReal.rpow_le_rpow hY (by norm_num)
  have h3 : ENNReal.ofReal z ≤ ENNReal.ofReal (C * Real.sqrt x * Real.sqrt y) := by
    refine h.trans ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hC, Real.sqrt_eq_rpow,
      Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg hx (by norm_num),
      ← ENNReal.ofReal_rpow_of_nonneg hy (by norm_num)]
    gcongr
  have hsx := Real.sq_sqrt hx
  have hsy := Real.sq_sqrt hy
  have hamgm : C * Real.sqrt x * Real.sqrt y ≤ C / 2 * (x + y) := by
    have := mul_nonneg hC (sq_nonneg (Real.sqrt x - Real.sqrt y))
    nlinarith
  rcases le_or_gt z 0 with hz | hz
  · exact hz.trans (by positivity)
  · rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
    exact h3.trans hamgm

/-- The geometric weights summed up to the scale `N`:
`∑_{k ∈ [m, N)} 3^{−(N−k)/2} ≤ r/(1 − r)`, `r = 3^{−1/2}`. -/
theorem sum_Ico_rpow_sub_le (m N : ℕ) :
    ∑ k ∈ Finset.Ico m N, (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((N : ℝ) - k))) ≤
      (3 : ℝ) ^ (-(1 / 2 : ℝ)) / (1 - (3 : ℝ) ^ (-(1 / 2 : ℝ))) := by
  have hr0 : 0 < (3 : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
  have hr1 : (3 : ℝ) ^ (-(1 / 2 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hpow : ∀ k ∈ Finset.Ico m N, (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((N : ℝ) - k))) =
      ((3 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (N - k) := by
    intro k hk
    rw [← Nat.cast_sub (Finset.mem_Ico.1 hk).2.le, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  rw [Finset.sum_congr rfl hpow]
  have h := sum_Ico_pow_sub_le hr0.le hr1 (a := m) (b := N) (n := N) (Nat.le_succ N)
  rwa [Nat.add_sub_cancel_left, pow_one] at h

/-- The geometric weights summed from the scale `m`: `∑_{k ∈ [m, N)} 3^{−(k−m)/2} ≤ (1 − r)⁻¹`,
`r = 3^{−1/2}`. -/
theorem sum_Ico_rpow_sub_le_inv (m N : ℕ) :
    ∑ k ∈ Finset.Ico m N, (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((k : ℝ) - m))) ≤
      (1 - (3 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ := by
  have hr0 : 0 < (3 : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
  have hr1 : (3 : ℝ) ^ (-(1 / 2 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hpow : ∀ k ∈ Finset.Ico m N, (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((k : ℝ) - m))) =
      ((3 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (k - m) := by
    intro k hk
    rw [← Nat.cast_sub (Finset.mem_Ico.1 hk).1, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  rw [Finset.sum_congr rfl hpow]
  exact sum_Ico_pow_sub_left_le hr0.le hr1 m N

/-- **The low-scale sum**: for `d ≥ 1`, `A, B ≥ 0` and `G = (1 − 3^{−1/2})⁻¹`,
`∑_{k ∈ [n₀, n₁)} 3^{−(n−k)/2} (A + B 3^{−d(k−n₀)}) ≤ G A 3^{−(n−n₁)/2} + G B 3^{−(n−n₀)/2}`. -/
theorem low_scale_sum_le {A B : ℝ} {d n₀ n₁ n : ℕ} (hd : 1 ≤ d) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∑ k ∈ Finset.Ico n₀ n₁, (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - k))) *
        (A + B * (3 : ℝ) ^ (-((d : ℝ) * ((k - n₀ : ℕ) : ℝ)))) ≤
      (1 - (3 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * A * (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - n₁))) +
        (1 - (3 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * B *
          (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - n₀))) := by
  have hr0 : 0 < (3 : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
  have hr1 : (3 : ℝ) ^ (-(1 / 2 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hG : (3 : ℝ) ^ (-(1 / 2 : ℝ)) / (1 - (3 : ℝ) ^ (-(1 / 2 : ℝ))) ≤
      (1 - (3 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ := by
    rw [← one_div]
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hterm : ∀ k ∈ Finset.Ico n₀ n₁, (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - k))) *
      (A + B * (3 : ℝ) ^ (-((d : ℝ) * ((k - n₀ : ℕ) : ℝ)))) ≤
      A * (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - n₁))) *
        (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n₁ : ℝ) - k))) +
      B * (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - n₀))) *
        (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((k : ℝ) - n₀))) := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.1 hk
    have hkn₀ : (n₀ : ℝ) ≤ k := by exact_mod_cast hk1
    have hcast : ((k - n₀ : ℕ) : ℝ) = (k : ℝ) - n₀ := Nat.cast_sub hk1
    have e1 : (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - k))) =
        (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - n₁))) *
          (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n₁ : ℝ) - k))) := by
      rw [← Real.rpow_add (by norm_num)]
      congr 1
      ring
    have e2 : (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - k))) *
        (3 : ℝ) ^ (-((d : ℝ) * ((k - n₀ : ℕ) : ℝ))) ≤
        (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - n₀))) *
          (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((k : ℝ) - n₀))) := by
      rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      rw [hcast]
      nlinarith
    calc (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - k))) *
          (A + B * (3 : ℝ) ^ (-((d : ℝ) * ((k - n₀ : ℕ) : ℝ))))
        = A * (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - k))) +
          B * ((3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - k))) *
            (3 : ℝ) ^ (-((d : ℝ) * ((k - n₀ : ℕ) : ℝ)))) := by ring
      _ ≤ A * ((3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - n₁))) *
            (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n₁ : ℝ) - k)))) +
          B * ((3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - n₀))) *
            (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((k : ℝ) - n₀)))) := by
          refine add_le_add (le_of_eq ?_) (mul_le_mul_of_nonneg_left e2 hB)
          rw [e1]
      _ = _ := by ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have s1 := sum_Ico_rpow_sub_le n₀ n₁
  have s2 := sum_Ico_rpow_sub_le_inv n₀ n₁
  have w1 : 0 ≤ A * (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - n₁))) := by positivity
  have w2 : 0 ≤ B * (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - n₀))) := by positivity
  calc A * (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - n₁))) *
        ∑ k ∈ Finset.Ico n₀ n₁, (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n₁ : ℝ) - k))) +
      B * (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - n₀))) *
        ∑ k ∈ Finset.Ico n₀ n₁, (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((k : ℝ) - n₀)))
      ≤ A * (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - n₁))) * (1 - (3 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ +
        B * (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - n₀))) *
          (1 - (3 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ := by
        gcongr
        exact s1.trans hG
    _ = _ := by ring

/-- **The real absorption step**: constants `C ≥ 0` depending only on the structural constants such
that `c₀ δ − KΔ ≤ (C_D/2)(x + y)` with `x = C_g(σ + t) + r_G`, `y = C_f(σ + t + δ²) + r_F`,
`δ ≤ ε₀`, `C_D C_f ε₀ ≤ c₀`, `Δ ≤ 4 g`, `g ≤ E t`, `σ ≤ A u`, `r_G ≤ C_{gr} u`,
`r_F ≤ C_{fr} u` and `u ≤ t` give `δ ≤ C t`. -/
theorem exists_absorbing_constant {c₀ CD K Cg Cf Cgr Cfr Aσ E : ℝ} (hc₀ : 0 < c₀) (hCD : 0 ≤ CD)
    (hK : 0 ≤ K) (hCg : 0 ≤ Cg) (hCf : 0 ≤ Cf) (hCgr : 0 ≤ Cgr) (hCfr : 0 ≤ Cfr)
    (hAσ : 0 ≤ Aσ) (hE : 0 ≤ E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε₀ δ Δ g σ₁ tt u rG rF : ℝ}, CD * Cf * ε₀ ≤ c₀ → 0 ≤ δ → δ ≤ ε₀ →
      0 ≤ u → u ≤ tt → 0 ≤ σ₁ → 0 ≤ rG → 0 ≤ rF →
      c₀ * δ - K * Δ ≤ CD / 2 * ((Cg * (σ₁ + tt) + rG) + (Cf * (σ₁ + tt + δ ^ 2) + rF)) →
      Δ ≤ 4 * g → g ≤ E * tt → σ₁ ≤ Aσ * u → rG ≤ Cgr * u → rF ≤ Cfr * u → δ ≤ C * tt := by
  refine ⟨2 / c₀ * (4 * K * E + CD / 2 * ((Cg + Cf) * (Aσ + 1) + Cgr + Cfr)), by positivity, ?_⟩
  intro ε₀ δ Δ g σ₁ tt u rG rF hε hδ0 hδε hu hut hσ0 hrG0 hrF0 hmain hΔ hg hσ hrG hrF
  have htt : 0 ≤ tt := hu.trans hut
  have hε0 : 0 ≤ ε₀ := hδ0.trans hδε
  have h1 : δ ^ 2 ≤ ε₀ * δ := by nlinarith
  have h2 : CD / 2 * (Cf * δ ^ 2) ≤ c₀ / 2 * δ := by
    have h3 : CD * Cf * δ ^ 2 ≤ CD * Cf * (ε₀ * δ) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h4 : CD * Cf * (ε₀ * δ) ≤ c₀ * δ := by
      have := mul_le_mul_of_nonneg_right hε hδ0
      linarith
    nlinarith
  have h5 : K * Δ ≤ 4 * K * E * tt := by
    have : Δ ≤ 4 * (E * tt) := hΔ.trans (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left this hK]
  have h6 : σ₁ + tt ≤ (Aσ + 1) * tt := by
    nlinarith [mul_le_mul_of_nonneg_left hut hAσ]
  have h7 : (Cg + Cf) * (σ₁ + tt) + rG + rF ≤
      ((Cg + Cf) * (Aσ + 1) + Cgr + Cfr) * tt := by
    nlinarith [mul_le_mul_of_nonneg_left h6 (add_nonneg hCg hCf),
      mul_le_mul_of_nonneg_left hut hCgr, mul_le_mul_of_nonneg_left hut hCfr]
  have h8 : CD / 2 * ((Cg * (σ₁ + tt) + rG) + (Cf * (σ₁ + tt + δ ^ 2) + rF)) ≤
      CD / 2 * (((Cg + Cf) * (Aσ + 1) + Cgr + Cfr) * tt) + c₀ / 2 * δ := by
    have : (Cg * (σ₁ + tt) + rG) + (Cf * (σ₁ + tt + δ ^ 2) + rF) =
        ((Cg + Cf) * (σ₁ + tt) + rG + rF) + Cf * δ ^ 2 := by ring
    rw [this, mul_add]
    have := mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ CD / 2)
    linarith
  have h9 : c₀ / 2 * δ ≤ (4 * K * E + CD / 2 * ((Cg + Cf) * (Aσ + 1) + Cgr + Cfr)) * tt := by
    nlinarith
  have h10 : δ ≤ 2 / c₀ * ((4 * K * E + CD / 2 * ((Cg + Cf) * (Aσ + 1) + Cgr + Cfr)) * tt) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc₀]
    nlinarith
  linarith

/-- **The weighted sum splits at the scale `n₁`**: with the weights `3^{−(n−k)/2}`, the part from
`[n₀, n₁)` is bounded by the deviation bound (`v_k ≤ A + B 3^{−d(k−n₀)}`, `δ_k − δ_n ≤ 1`), and the
part from `[n₁, n]` is at most the sum with the weights `3^{−(n−k)/4}`. -/
theorem scale_sum_le_low_add_high {d : ℕ} (hd : 1 ≤ d) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    {n₀ n₁ n : ℕ} (h01 : n₀ ≤ n₁) (h1n : n₁ ≤ n) (v : ℕ → ENNReal) (δ : ℕ → ℝ)
    (hv : ∀ k, n₀ ≤ k →
      v k ≤ ENNReal.ofReal (A + B * (3 : ℝ) ^ (-((d : ℝ) * ((k - n₀ : ℕ) : ℝ)))))
    (hδ : ∀ k, n₀ ≤ k → δ k - δ n ≤ 1) :
    ∑ k ∈ Finset.Icc n₀ n, ENNReal.ofReal ((3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - k)))) *
        (v k + ENNReal.ofReal (δ k - δ n)) ≤
      ENNReal.ofReal ((1 - (3 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * (A + 1) *
          (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - n₁))) +
        (1 - (3 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * B *
          (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - n₀)))) +
      ∑ k ∈ Finset.Icc n₁ n, ENNReal.ofReal ((3 : ℝ) ^ (-((1 / 4 : ℝ) * ((n : ℝ) - k)))) *
        (v k + ENNReal.ofReal (δ k - δ n)) := by
  have hunion : Finset.Icc n₀ n = Finset.Ico n₀ n₁ ∪ Finset.Icc n₁ n := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_Ico, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Ico n₀ n₁) (Finset.Icc n₁ n) := by
    rw [Finset.disjoint_left]
    intro k hk hk'
    simp only [Finset.mem_Icc, Finset.mem_Ico] at hk hk'
    omega
  rw [hunion, Finset.sum_union hdisj]
  refine add_le_add ?_ ?_
  · have hterm : ∀ k ∈ Finset.Ico n₀ n₁,
        ENNReal.ofReal ((3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - k)))) *
          (v k + ENNReal.ofReal (δ k - δ n)) ≤
        ENNReal.ofReal ((3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - k))) *
          ((A + 1) + B * (3 : ℝ) ^ (-((d : ℝ) * ((k - n₀ : ℕ) : ℝ))))) := by
      intro k hk
      have hk1 := (Finset.mem_Ico.1 hk).1
      have hB0 : 0 ≤ B * (3 : ℝ) ^ (-((d : ℝ) * ((k - n₀ : ℕ) : ℝ))) := by positivity
      calc ENNReal.ofReal ((3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - k)))) *
            (v k + ENNReal.ofReal (δ k - δ n))
          ≤ ENNReal.ofReal ((3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - k)))) *
            (ENNReal.ofReal (A + B * (3 : ℝ) ^ (-((d : ℝ) * ((k - n₀ : ℕ) : ℝ)))) +
              ENNReal.ofReal 1) :=
            mul_le_mul_right (add_le_add (hv k hk1) (ENNReal.ofReal_le_ofReal (hδ k hk1))) _
        _ = _ := by
            rw [← ENNReal.ofReal_add (by positivity) zero_le_one,
              ← ENNReal.ofReal_mul (by positivity)]
            congr 2
            ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    exact low_scale_sum_le (A := A + 1) (B := B) hd (by linarith) hB
  · refine Finset.sum_le_sum fun k hk => ?_
    have hkn := (Finset.mem_Icc.1 hk).2
    have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)

/-- **A polynomial remainder is absorbed by the gap**: if `(3 M²)^P ≤ 3^{N/4}`, `κ ≥ 1/4`,
`n₀ + N ≤ n` and `0 ≤ C`, then `C (M²)^P 3^{−κ(n−n₀)} ≤ C 3^{−(n−(n₀+N))/4}`. -/
theorem remainder_le_of_pow_le {C M κ : ℝ} {P N n₀ n : ℕ} (hC : 0 ≤ C)
    (hP : (3 * M ^ 2) ^ P ≤ (3 : ℝ) ^ ((1 / 4 : ℝ) * N)) (hκ : 1 / 4 ≤ κ) (hn : n₀ + N ≤ n) :
    C * (M ^ 2) ^ P * (3 : ℝ) ^ (-(κ * ((n : ℝ) - n₀))) ≤
      C * (3 : ℝ) ^ (-((1 / 4 : ℝ) * ((n : ℝ) - ((n₀ + N : ℕ) : ℝ)))) := by
  have hpow : (M ^ 2) ^ P ≤ (3 : ℝ) ^ ((1 / 4 : ℝ) * N) :=
    (pow_le_pow_left₀ (by positivity) (by linarith [sq_nonneg M]) P).trans hP
  have h := mul_rpow_le_of_le_three_rpow hpow hκ hn
  calc C * (M ^ 2) ^ P * (3 : ℝ) ^ (-(κ * ((n : ℝ) - n₀)))
      = C * ((M ^ 2) ^ P * (3 : ℝ) ^ (-(κ * ((n : ℝ) - n₀)))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h hC

/-- **The low scales are absorbed**: with `G = (1 − 3^{−1/2})⁻¹`, the weighted sum over `[n₀, n]`
of `v_k + δ_k − δ_n` is at most `σ₁` plus the sum over `[n₀ + N, n]` with the weights
`3^{−(n−k)/4}`, where `0 ≤ σ₁ ≤ (G (C_{d₁} 2² + 1) + G C_{d₂}) 3^{−(n−(n₀+N))/4}`; here
`v_k ≤ C_{d₁} 2² + C_{d₂} (3 M²)^{P_d} 3^{−d(k−n₀)}`, `δ_k − δ_n ≤ 1` and
`(3 M²)^{P_d} ≤ 3^{N/4}`. -/
theorem exists_low_scale_bound {Gc Cd₁ Cd₂ M : ℝ} {d Pd N n₀ n : ℕ} (hd : 1 ≤ d)
    (hGc : Gc = (1 - (3 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹) (hCd₁ : 0 ≤ Cd₁) (hCd₂ : 0 ≤ Cd₂)
    (hpd : (3 * M ^ 2) ^ Pd ≤ (3 : ℝ) ^ ((1 / 4 : ℝ) * N)) (hn : n₀ + N ≤ n)
    (v : ℕ → ENNReal) (δ : ℕ → ℝ)
    (hv : ∀ k, n₀ ≤ k → v k ≤ ENNReal.ofReal (Cd₁ * 2 ^ 2 + Cd₂ * (M ^ 2 * (1 + 2)) ^ Pd *
      (3 : ℝ) ^ (-((d : ℝ) * ((k - n₀ : ℕ) : ℝ)))))
    (hδ : ∀ k, n₀ ≤ k → δ k - δ n ≤ 1) :
    ∃ σ₁ : ℝ, 0 ≤ σ₁ ∧
      σ₁ ≤ (Gc * (Cd₁ * 2 ^ 2 + 1) + Gc * Cd₂) *
        (3 : ℝ) ^ (-((1 / 4 : ℝ) * ((n : ℝ) - ((n₀ + N : ℕ) : ℝ)))) ∧
      ∑ k ∈ Finset.Icc n₀ n, ENNReal.ofReal ((3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - k)))) *
          (v k + ENNReal.ofReal (δ k - δ n)) ≤
        ENNReal.ofReal σ₁ + ∑ k ∈ Finset.Icc (n₀ + N) n,
          ENNReal.ofReal ((3 : ℝ) ^ (-((1 / 4 : ℝ) * ((n : ℝ) - k)))) *
            (v k + ENNReal.ofReal (δ k - δ n)) := by
  have hr1 : (3 : ℝ) ^ (-(1 / 2 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hGc0 : 0 ≤ Gc := by
    rw [hGc]
    exact inv_nonneg.2 (by linarith)
  have hS := scale_sum_le_low_add_high (d := d) hd (A := Cd₁ * 2 ^ 2)
    (B := Cd₂ * (M ^ 2 * (1 + 2)) ^ Pd) (by positivity) (by positivity) (n₀ := n₀)
    (n₁ := n₀ + N) (n := n) (by omega) hn v δ hv hδ
  obtain ⟨σ₁, hσ₁⟩ : ∃ σ₁ : ℝ, σ₁ = Gc * (Cd₁ * 2 ^ 2 + 1) *
      (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - ((n₀ + N : ℕ) : ℝ)))) +
      Gc * (Cd₂ * (M ^ 2 * (1 + 2)) ^ Pd) * (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - n₀))) :=
    ⟨_, rfl⟩
  rw [← hGc, ← hσ₁] at hS
  refine ⟨σ₁, by rw [hσ₁]; positivity, ?_, hS⟩
  have hw1 : (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - ((n₀ + N : ℕ) : ℝ)))) ≤
      (3 : ℝ) ^ (-((1 / 4 : ℝ) * ((n : ℝ) - ((n₀ + N : ℕ) : ℝ)))) := by
    have : ((n₀ + N : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hpd' : (M ^ 2 * (1 + 2)) ^ Pd ≤ (3 : ℝ) ^ ((1 / 4 : ℝ) * N) := by
    rw [show M ^ 2 * (1 + 2) = 3 * M ^ 2 by ring]
    exact hpd
  have hX2 := mul_rpow_le_of_le_three_rpow hpd' (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2) hn
  have h1 : Gc * (Cd₁ * 2 ^ 2 + 1) *
      (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - ((n₀ + N : ℕ) : ℝ)))) ≤
      Gc * (Cd₁ * 2 ^ 2 + 1) * (3 : ℝ) ^ (-((1 / 4 : ℝ) * ((n : ℝ) - ((n₀ + N : ℕ) : ℝ)))) :=
    mul_le_mul_of_nonneg_left hw1 (by positivity)
  have h2 : Gc * (Cd₂ * (M ^ 2 * (1 + 2)) ^ Pd) *
      (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - n₀))) =
      Gc * Cd₂ * ((M ^ 2 * (1 + 2)) ^ Pd *
      (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - n₀)))) := by ring
  have h3 : Gc * Cd₂ * ((M ^ 2 * (1 + 2)) ^ Pd *
      (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - n₀)))) ≤
      Gc * Cd₂ * (3 : ℝ) ^ (-((1 / 4 : ℝ) * ((n : ℝ) - ((n₀ + N : ℕ) : ℝ)))) :=
    mul_le_mul_of_nonneg_left hX2 (by positivity)
  rw [hσ₁]
  linarith

/-- **The term at the scale `n − m₀`**: if the sum with the weights `3^{−(n−k)/4}` over
`[n₀ + N, n]` is at most `ofReal t` and `n₀ + N + m₀ ≤ n`, then `δ_{n−m₀} − δ_n ≤ 3^{m₀/4} t`. -/
theorem gap_le_of_sum_le {tt : ℝ} {m₀ n₀ N n : ℕ} (v : ℕ → ENNReal) (δ : ℕ → ℝ)
    (htt0 : 0 ≤ tt) (hn : n₀ + N + m₀ ≤ n)
    (hsum : ∑ k ∈ Finset.Icc (n₀ + N) n,
      ENNReal.ofReal ((3 : ℝ) ^ (-((1 / 4 : ℝ) * ((n : ℝ) - k)))) *
        (v k + ENNReal.ofReal (δ k - δ n)) ≤ ENNReal.ofReal tt) :
    δ (n - m₀) - δ n ≤ (3 : ℝ) ^ ((1 / 4 : ℝ) * m₀) * tt := by
  have hk₀ : n - m₀ ∈ Finset.Icc (n₀ + N) n := Finset.mem_Icc.2 ⟨by omega, Nat.sub_le n m₀⟩
  have h1 := Finset.single_le_sum (f := fun k : ℕ =>
    ENNReal.ofReal ((3 : ℝ) ^ (-((1 / 4 : ℝ) * ((n : ℝ) - k)))) *
      (v k + ENNReal.ofReal (δ k - δ n))) (s := Finset.Icc (n₀ + N) n) (fun k _ => bot_le) hk₀
  have hcast : ((n : ℝ) - ((n - m₀ : ℕ) : ℝ)) = m₀ := by
    rw [Nat.cast_sub (by omega)]
    ring
  simp only [hcast] at h1
  have h2 : ENNReal.ofReal ((3 : ℝ) ^ (-((1 / 4 : ℝ) * (m₀ : ℝ)))) *
      ENNReal.ofReal (δ (n - m₀) - δ n) ≤ ENNReal.ofReal tt :=
    calc ENNReal.ofReal ((3 : ℝ) ^ (-((1 / 4 : ℝ) * (m₀ : ℝ)))) *
          ENNReal.ofReal (δ (n - m₀) - δ n)
        ≤ ENNReal.ofReal ((3 : ℝ) ^ (-((1 / 4 : ℝ) * (m₀ : ℝ)))) *
          (v (n - m₀) + ENNReal.ofReal (δ (n - m₀) - δ n)) :=
          mul_le_mul_right le_add_self _
      _ ≤ _ := h1
      _ ≤ _ := hsum
  rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff htt0] at h2
  have hE : (3 : ℝ) ^ ((1 / 4 : ℝ) * m₀) * (3 : ℝ) ^ (-((1 / 4 : ℝ) * (m₀ : ℝ))) = 1 := by
    rw [← Real.rpow_add (by norm_num)]
    simp
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (3 : ℝ) ^ ((1 / 4 : ℝ) * m₀))
  calc δ (n - m₀) - δ n = (3 : ℝ) ^ ((1 / 4 : ℝ) * m₀) *
        ((3 : ℝ) ^ (-((1 / 4 : ℝ) * (m₀ : ℝ))) * (δ (n - m₀) - δ n)) := by
        rw [← mul_assoc, hE, one_mul]
    _ ≤ _ := h3

/-- **The assembly of the normalized clause for large `n`**: from the integrated div–curl inequality
`ofReal (c₀ δ_n − KΔ) ≤ C_D X^{1/2} Y^{1/2}`, the majorant bounds `X ≤ C_g S + r_G`,
`Y ≤ C_f (S + δ_n²) + r_F` in terms of the weighted sum `S` over `[n₀, n]`, the coarse deviation
bound on `[n₀, n₁)` and the absorbing scale `n₁ = n₀ + N`, with `(3 M²)^P ≤ 3^{N/4}`, there is a
constant `C`, depending only on the structural constants, with
`δ_n ≤ C (Σ_{k=n₁}^n 3^{−(n−k)/4}(v_k + δ_k − δ_n) + 3^{−(n−n₁)/4})`. -/
theorem exists_weak_input_constant {c₀ CD K Cg Cf Cgr Cfr Cd₁ Cd₂ : ℝ} {d m₀ Pg Pf Pd : ℕ}
    (hd : 1 ≤ d) (hc₀ : 0 < c₀) (hCD : 0 ≤ CD) (hK : 0 ≤ K) (hCg : 0 ≤ Cg) (hCf : 0 ≤ Cf)
    (hCgr : 0 ≤ Cgr) (hCfr : 0 ≤ Cfr) (hCd₁ : 0 ≤ Cd₁) (hCd₂ : 0 ≤ Cd₂) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε₀ ε M : ℝ} {n₀ N n : ℕ} (v : ℕ → ENNReal) (δ : ℕ → ℝ) (X Y : ENNReal)
      (Δ : ℝ), 2 ≤ M → CD * Cf * ε₀ ≤ c₀ → ε₀ ≤ 1 → ε ≤ ε₀ →
      (3 * M ^ 2) ^ Pg ≤ (3 : ℝ) ^ ((1 / 4 : ℝ) * N) →
      (3 * M ^ 2) ^ Pf ≤ (3 : ℝ) ^ ((1 / 4 : ℝ) * N) →
      (3 * M ^ 2) ^ Pd ≤ (3 : ℝ) ^ ((1 / 4 : ℝ) * N) →
      n₀ + N + m₀ ≤ n → (∀ k, 0 ≤ δ k) → (∀ k, n₀ ≤ k → δ k ≤ ε) →
      (∀ k, n₀ ≤ k → v k ≤ ENNReal.ofReal (Cd₁ * 2 ^ 2 + Cd₂ * (M ^ 2 * (1 + 2)) ^ Pd *
        (3 : ℝ) ^ (-((d : ℝ) * ((k - n₀ : ℕ) : ℝ))))) →
      ENNReal.ofReal (c₀ * δ n - K * Δ) ≤ ENNReal.ofReal CD * X ^ (1 / 2 : ℝ) * Y ^ (1 / 2 : ℝ) →
      Δ ≤ 4 * (δ (n - m₀) - δ n) →
      X ≤ ENNReal.ofReal Cg * (∑ k ∈ Finset.Icc n₀ n,
          ENNReal.ofReal ((3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - k)))) *
            (v k + ENNReal.ofReal (δ k - δ n))) +
        ENNReal.ofReal (Cgr * (M ^ 2) ^ Pg * (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - n₀)))) →
      Y ≤ ENNReal.ofReal Cf * ((∑ k ∈ Finset.Icc n₀ n,
          ENNReal.ofReal ((3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - k)))) *
            (v k + ENNReal.ofReal (δ k - δ n))) + ENNReal.ofReal (δ n ^ 2)) +
        ENNReal.ofReal (Cfr * (M ^ 2) ^ Pf * (3 : ℝ) ^ (-((1 / 4 : ℝ) * ((n : ℝ) - n₀)))) →
      ENNReal.ofReal (δ n) ≤ ENNReal.ofReal C *
        (∑ k ∈ Finset.Icc (n₀ + N) n,
            ENNReal.ofReal ((3 : ℝ) ^ (-((1 / 4 : ℝ) * ((n : ℝ) - k)))) *
              (v k + ENNReal.ofReal (δ k - δ n)) +
          ENNReal.ofReal ((3 : ℝ) ^ (-((1 / 4 : ℝ) * ((n : ℝ) - ((n₀ + N : ℕ) : ℝ)))))) := by
  obtain ⟨Gc, hGc⟩ : ∃ Gc : ℝ, Gc = (1 - (3 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ := ⟨_, rfl⟩
  have hr1 : (3 : ℝ) ^ (-(1 / 2 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hGc0 : 0 ≤ Gc := by
    rw [hGc]
    exact inv_nonneg.2 (by linarith)
  obtain ⟨C, hC0, hcore⟩ := exists_absorbing_constant (c₀ := c₀) (CD := CD) (K := K) (Cg := Cg)
    (Cf := Cf) (Cgr := Cgr) (Cfr := Cfr) (Aσ := Gc * (Cd₁ * 2 ^ 2 + 1) + Gc * Cd₂)
    (E := (3 : ℝ) ^ ((1 / 4 : ℝ) * m₀)) hc₀ hCD hK hCg hCf hCgr hCfr (by positivity)
    (by positivity)
  refine ⟨C + 1, by linarith, ?_⟩
  intro ε₀ ε M n₀ N n v δ X Y Δ hM hε₀ hε₀1 hεε₀ hpg hpf hpd hm hδ0 hδε hlowv hmain hΔ hX hY
  have hε1 : ε ≤ 1 := hεε₀.trans hε₀1
  have hM0 : 0 ≤ M := by linarith
  have hn₀N : n₀ + N ≤ n := by omega
  have hn₀n : n₀ ≤ n := by omega
  have hnn₁ : (0 : ℝ) ≤ (n : ℝ) - ((n₀ + N : ℕ) : ℝ) := sub_nonneg.2 (by exact_mod_cast hn₀N)
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (3 : ℝ) ^ (-((1 / 4 : ℝ) * ((n : ℝ) - ((n₀ + N : ℕ) : ℝ)))) :=
    ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  rw [← hu]
  obtain ⟨T, hT⟩ : ∃ T : ENNReal, T = ∑ k ∈ Finset.Icc (n₀ + N) n,
      ENNReal.ofReal ((3 : ℝ) ^ (-((1 / 4 : ℝ) * ((n : ℝ) - k)))) *
        (v k + ENNReal.ofReal (δ k - δ n)) + ENNReal.ofReal u := ⟨_, rfl⟩
  rw [← hT]
  have hu_le : ENNReal.ofReal u ≤ T := by rw [hT]; exact le_add_self
  have hsum_le : ∑ k ∈ Finset.Icc (n₀ + N) n,
      ENNReal.ofReal ((3 : ℝ) ^ (-((1 / 4 : ℝ) * ((n : ℝ) - k)))) *
        (v k + ENNReal.ofReal (δ k - δ n)) ≤ T := by rw [hT]; exact le_self_add
  by_cases hTtop : T = ⊤
  · rw [hTtop, ENNReal.mul_top (by simp; linarith)]
    exact le_top
  refine le_trans ?_ (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right
    zero_le_one : C ≤ C + 1)) T)
  obtain ⟨tt, htt0, hTtt⟩ : ∃ tt : ℝ, 0 ≤ tt ∧ T = ENNReal.ofReal tt :=
    ⟨T.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hTtop).symm⟩
  have hut : u ≤ tt := by
    have h := hu_le
    rw [hTtt] at h
    exact (ENNReal.ofReal_le_ofReal_iff htt0).1 h
  -- the absorbed constants
  have hrG : Cgr * (M ^ 2) ^ Pg * (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - n₀))) ≤ Cgr * u := by
    rw [hu]
    exact remainder_le_of_pow_le hCgr hpg (by norm_num) hn₀N
  have hrF : Cfr * (M ^ 2) ^ Pf * (3 : ℝ) ^ (-((1 / 4 : ℝ) * ((n : ℝ) - n₀))) ≤ Cfr * u := by
    rw [hu]
    exact remainder_le_of_pow_le hCfr hpf le_rfl hn₀N
  have hrG0 : 0 ≤ Cgr * (M ^ 2) ^ Pg * (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - n₀))) := by
    positivity
  have hrF0 : 0 ≤ Cfr * (M ^ 2) ^ Pf * (3 : ℝ) ^ (-((1 / 4 : ℝ) * ((n : ℝ) - n₀))) := by
    positivity
  -- the low-scale sum
  obtain ⟨σ₁, hσ₁0, hσ, hS⟩ := exists_low_scale_bound hd hGc hCd₁ hCd₂ hpd hn₀N v δ hlowv
    (fun k hk => by linarith [hδε k hk, hδ0 n])
  rw [← hu] at hσ
  have hSle : ∑ k ∈ Finset.Icc n₀ n, ENNReal.ofReal ((3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - k)))) *
      (v k + ENNReal.ofReal (δ k - δ n)) ≤ ENNReal.ofReal σ₁ + ENNReal.ofReal tt := by
    refine hS.trans ?_
    rw [← hTtt]
    exact add_le_add le_rfl hsum_le
  have hXr : X ≤ ENNReal.ofReal (Cg * (σ₁ + tt) + Cgr * (M ^ 2) ^ Pg *
      (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - n₀)))) := by
    refine hX.trans ?_
    rw [ENNReal.ofReal_add (by positivity) hrG0, ENNReal.ofReal_mul hCg,
      ENNReal.ofReal_add hσ₁0 htt0]
    gcongr
  have hYr : Y ≤ ENNReal.ofReal (Cf * (σ₁ + tt + δ n ^ 2) + Cfr * (M ^ 2) ^ Pf *
      (3 : ℝ) ^ (-((1 / 4 : ℝ) * ((n : ℝ) - n₀)))) := by
    refine hY.trans ?_
    rw [ENNReal.ofReal_add (by positivity) hrF0, ENNReal.ofReal_mul hCf,
      ENNReal.ofReal_add (add_nonneg hσ₁0 htt0) (sq_nonneg _), ENNReal.ofReal_add hσ₁0 htt0]
    gcongr
  have hreal := le_half_mul_add_of_ofReal_le_sqrt_mul hCD (by positivity) (by positivity)
    hXr hYr hmain
  -- the term at the scale `n - m₀`
  have hg := gap_le_of_sum_le v δ htt0 (by omega) (hsum_le.trans hTtt.le)
  have hfin := hcore hε₀ (hδ0 n) ((hδε n hn₀n).trans hεε₀) hu0 hut hσ₁0 hrG0 hrF0 hreal hΔ hg
    hσ hrG hrF
  calc ENNReal.ofReal (δ n) ≤ ENNReal.ofReal (C * tt) := ENNReal.ofReal_le_ofReal hfin
    _ = ENNReal.ofReal C * T := by rw [ENNReal.ofReal_mul hC0, hTtt]

/-- **The small parameter**: for `c₀ > 0` and `C_D, C_f ≥ 0` there is `ε₀ ∈ (0, 1]` with
`C_D C_f ε₀ ≤ c₀`. -/
theorem exists_small_eps {c₀ CD Cf : ℝ} (hc₀ : 0 < c₀) (hCD : 0 ≤ CD) (hCf : 0 ≤ Cf) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧ CD * Cf * ε₀ ≤ c₀ := by
  obtain ⟨ε₀, hε₀def⟩ : ∃ ε₀ : ℝ, ε₀ = min 1 (c₀ / (CD * Cf + 1)) := ⟨_, rfl⟩
  have hε₀pos : 0 < ε₀ := by
    rw [hε₀def]
    exact lt_min one_pos (div_pos hc₀ (by positivity))
  refine ⟨ε₀, hε₀pos, hε₀def ▸ min_le_left _ _, ?_⟩
  have h1 : ε₀ ≤ c₀ / (CD * Cf + 1) := hε₀def ▸ min_le_right _ _
  rw [le_div_iff₀ (by positivity)] at h1
  linarith

/-- **The conductances normalized at the scale `n₀`**: for a law of range `R` with constant
`M ≥ 2`, scalar means `a, b` in the identity-multiple form, `ε ≤ 1` and
`a_{n₀} − b_{n₀}⁻¹ ≤ ε/M`, the conductances `c' = c/(a_{n₀}/b_{n₀})^{1/2}` form a law of range `R`
with constant `M²`, and their scalar means `a', b'` satisfy `a'_k, b'_k ∈ [1/2, 2]` and
`δ'_k = a'_k − b'_k⁻¹ ≤ ε` for `k ≥ n₀`, `δ' ≥ 0`, `b' > 0`, and `a', b'` are antitone. -/
theorem normalized_conductance_facts {M R ε : ℝ} (hd : 1 ≤ d) (hM : 2 ≤ M) (hε1 : ε ≤ 1)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (c : Ω → Edge d → ℝ) (hc : ∀ ω e, 0 < c ω e) (hcm : ∀ e, Measurable fun ω => c ω e)
    (hlaw : IsFiniteRangeLaw d M R μ c) (a b : ℕ → ℝ)
    (hab : ∀ n i j, ∫ ω, triadicA c hc n ω i j ∂μ = a n * (1 : Matrix (Fin d) (Fin d) ℝ) i j ∧
      ∫ ω, triadicB c hc n ω i j ∂μ = b n * (1 : Matrix (Fin d) (Fin d) ℝ) i j)
    (n₀ : ℕ) (hδ₀ : a n₀ - (b n₀)⁻¹ ≤ ε / M) (c' : Ω → Edge d → ℝ) (hc' : ∀ ω e, 0 < c' ω e)
    (hcc' : ∀ ω e, c' ω e = c ω e / Real.sqrt (a n₀ / b n₀)) (a' b' : ℕ → ℝ)
    (hab' : ∀ n i j,
      ∫ ω, triadicA c' hc' n ω i j ∂μ = a' n * (1 : Matrix (Fin d) (Fin d) ℝ) i j ∧
      ∫ ω, triadicB c' hc' n ω i j ∂μ = b' n * (1 : Matrix (Fin d) (Fin d) ℝ) i j) :
    IsFiniteRangeLaw d (M ^ 2) R μ c' ∧ (∀ e, Measurable fun ω => c' ω e) ∧
      (∀ k, n₀ ≤ k → 1 / 2 ≤ a' k ∧ a' k ≤ 2 ∧ 1 / 2 ≤ b' k ∧ b' k ≤ 2) ∧
      (∀ k, 0 ≤ a' k - (b' k)⁻¹) ∧ (∀ k, 0 < b' k) ∧ Antitone a' ∧ Antitone b' ∧
      ∀ k, n₀ ≤ k → a' k - (b' k)⁻¹ ≤ ε := by
  have hM1 : 1 ≤ M := by linarith
  have hM0 : 0 < M := by linarith
  obtain ⟨hbd, -, -⟩ :=
    scalar_means_bounds_and_antitone_of_eq_mul_one hd hM0 μ c hc hcm hlaw a b hab
  have han : ∀ k, 0 < a k := fun k => lt_of_lt_of_le (inv_pos.2 hM0) (hbd k).1
  have hbn : ∀ k, 0 < b k := fun k => lt_of_lt_of_le (inv_pos.2 hM0) (hbd k).2.2.1
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt (a n₀ / b n₀) := ⟨_, rfl⟩
  have hsq : 0 < a n₀ / b n₀ := div_pos (han n₀) (hbn n₀)
  have hsM : M⁻¹ ≤ s ∧ s ≤ M := by
    obtain ⟨ha1, ha2, hb1, hb2, -⟩ := hbd n₀
    have hMi : 0 < M⁻¹ := inv_pos.2 hM0
    have hq1 : M⁻¹ ^ 2 ≤ a n₀ / b n₀ := by
      rw [le_div_iff₀ (hbn n₀)]
      calc M⁻¹ ^ 2 * b n₀ ≤ M⁻¹ ^ 2 * M := mul_le_mul_of_nonneg_left hb2 (by positivity)
        _ = M⁻¹ := by field_simp
        _ ≤ a n₀ := ha1
    have hq2 : a n₀ / b n₀ ≤ M ^ 2 := by
      rw [div_le_iff₀ (hbn n₀)]
      have h1 : M ^ 2 * M⁻¹ ≤ M ^ 2 * b n₀ := mul_le_mul_of_nonneg_left hb1 (by positivity)
      have h2 : M ^ 2 * M⁻¹ = M := by field_simp
      linarith
    refine ⟨?_, ?_⟩
    · rw [hs]
      exact (Real.le_sqrt hMi.le hsq.le).2 hq1
    · rw [hs]
      exact (Real.sqrt_le_left hM0.le).2 hq2
  have hc'eq : c' = fun ω e => c ω e / s := by
    funext ω e
    rw [hcc' ω e, hs]
  have hlaw' : IsFiniteRangeLaw d (M ^ 2) R μ c' := by
    rw [hc'eq]
    exact isFiniteRangeLaw_div hM1 μ c hcm hc hlaw s hsM
  have hcm' : ∀ e, Measurable fun ω => c' ω e := by
    intro e
    simp only [hc'eq]
    exact (hcm e).div_const s
  obtain ⟨hform, hσeq, hσsq, hσpos, hnm⟩ := normalized_means hd hM1 μ c hc hcm hlaw a b hab n₀ c'
    hc' hcc' a' b' hab'
  obtain ⟨h1σ, h2σ, hσε⟩ := normalized_scale_bounds hM0 (hbn n₀) (hbd n₀).2.2.2.1
    (hbd n₀).2.2.2.2.1 hδ₀ hε1 hσpos hσsq
  have hmeans' : ∀ k, n₀ ≤ k → 1 / 2 ≤ a' k ∧ a' k ≤ 2 ∧ 1 / 2 ≤ b' k ∧ b' k ≤ 2 := by
    intro k hk
    obtain ⟨h1, h2, h3, h4⟩ := hnm k hk
    have hi : 1 / 2 ≤ (a' n₀)⁻¹ := by
      rw [← one_div]
      exact one_div_le_one_div_of_le hσpos h2σ
    exact ⟨hi.trans h1, h2.trans h2σ, hi.trans h3, h4.trans h2σ⟩
  have hM2 : 0 < M ^ 2 := by positivity
  obtain ⟨hprops', hant', hantb'⟩ :=
    scalar_means_bounds_and_antitone_of_eq_mul_one hd hM2 μ c' hc' hcm' hlaw' a' b' hab'
  have hb'pos : ∀ k, 0 < b' k := fun k => lt_of_lt_of_le (inv_pos.2 hM2) (hprops' k).2.2.1
  have hδmono : ∀ k l, k ≤ l → a' l - (b' l)⁻¹ ≤ a' k - (b' k)⁻¹ := by
    intro k l hkl
    have h1 := hant' hkl
    have h2 : (b' k)⁻¹ ≤ (b' l)⁻¹ := inv_anti₀ (hb'pos l) (hantb' hkl)
    linarith
  refine ⟨hlaw', hcm', hmeans', fun k => (hprops' k).2.2.2.2.1, hb'pos, hant', hantb',
    fun k hk => ?_⟩
  refine (hδmono n₀ k hk).trans ?_
  rw [← hσeq]
  exact hσε

/-- **The scale `n` is within `m₀ + 2` of `n₁`**: if `δ_n ≤ 1`, `0 ≤ C` and either
`n < n₁ + m₀` or `n < m₀ + 2`, then `δ_n` is at most
`(C + 3^{(m₀+2)/4} + 1) (Σ_{k=n₁}^n 3^{−(n−k)/4}(v_k + δ_k − δ_n) + 3^{−(n−n₁)/4})`:
the last term alone suffices. -/
theorem normalized_clause_of_near_scale {C : ℝ} {m₀ n₁ n : ℕ} (v : ℕ → ENNReal) (δ : ℕ → ℝ)
    (hC : 0 ≤ C) (hδ1 : δ n ≤ 1) (hcase : ¬(n₁ + m₀ ≤ n ∧ m₀ + 2 ≤ n)) :
    ENNReal.ofReal (δ n) ≤ ENNReal.ofReal (C + (3 : ℝ) ^ ((1 / 4 : ℝ) * ((m₀ : ℝ) + 2)) + 1) *
      (∑ k ∈ Finset.Icc n₁ n, ENNReal.ofReal ((3 : ℝ) ^ (-((1 / 4 : ℝ) * ((n : ℝ) - k)))) *
          (v k + ENNReal.ofReal (δ k - δ n)) +
        ENNReal.ofReal ((3 : ℝ) ^ (-((1 / 4 : ℝ) * ((n : ℝ) - n₁))))) := by
  have hC₂0 : 0 ≤ C + (3 : ℝ) ^ ((1 / 4 : ℝ) * ((m₀ : ℝ) + 2)) + 1 := by positivity
  have hnn : (n : ℝ) - n₁ ≤ (m₀ : ℝ) + 2 := by
    have h : n < n₁ + m₀ ∨ n < m₀ + 2 := by omega
    have h0 : (0 : ℝ) ≤ n₁ := Nat.cast_nonneg n₁
    rcases h with h | h
    · have : (n : ℝ) < n₁ + m₀ := by exact_mod_cast h
      linarith
    · have : (n : ℝ) < m₀ + 2 := by exact_mod_cast h
      linarith
  have hu : 1 ≤ (3 : ℝ) ^ ((1 / 4 : ℝ) * ((m₀ : ℝ) + 2)) *
      (3 : ℝ) ^ (-((1 / 4 : ℝ) * ((n : ℝ) - n₁))) := by
    rw [← Real.rpow_add (by norm_num)]
    exact Real.one_le_rpow (by norm_num) (by linarith)
  have hu0 : 0 ≤ (3 : ℝ) ^ (-((1 / 4 : ℝ) * ((n : ℝ) - n₁))) := by positivity
  have hlast : ENNReal.ofReal ((3 : ℝ) ^ (-((1 / 4 : ℝ) * ((n : ℝ) - n₁)))) ≤
      ∑ k ∈ Finset.Icc n₁ n, ENNReal.ofReal ((3 : ℝ) ^ (-((1 / 4 : ℝ) * ((n : ℝ) - k)))) *
        (v k + ENNReal.ofReal (δ k - δ n)) +
      ENNReal.ofReal ((3 : ℝ) ^ (-((1 / 4 : ℝ) * ((n : ℝ) - n₁)))) := le_add_self
  calc ENNReal.ofReal (δ n)
      ≤ ENNReal.ofReal ((C + (3 : ℝ) ^ ((1 / 4 : ℝ) * ((m₀ : ℝ) + 2)) + 1) *
          (3 : ℝ) ^ (-((1 / 4 : ℝ) * ((n : ℝ) - n₁)))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h2 := mul_le_mul_of_nonneg_right (by linarith : (3 : ℝ) ^ ((1 / 4 : ℝ) *
          ((m₀ : ℝ) + 2)) ≤ C + (3 : ℝ) ^ ((1 / 4 : ℝ) * ((m₀ : ℝ) + 2)) + 1) hu0
        linarith
    _ = ENNReal.ofReal (C + (3 : ℝ) ^ ((1 / 4 : ℝ) * ((m₀ : ℝ) + 2)) + 1) *
          ENNReal.ofReal ((3 : ℝ) ^ (-((1 / 4 : ℝ) * ((n : ℝ) - n₁)))) :=
        ENNReal.ofReal_mul hC₂0
    _ ≤ _ := mul_le_mul_right hlast _

/-- **The normalized clause of the weak-norm input** (e:weak-input), in the form of the second
clause of `LatticeHC.Frozen.weak_norm_input` with `κ₀ = 1/4`: there are `ε₀, C₁, C₂` depending on
`d` only such that, for every law of range `R` with constant `M ≥ 2`, every `ε ≤ ε₀` and
`n₀ ≥ r_R` with `δ_{n₀} ≤ ε/M`, the conductances `c' = c/(a_{n₀}/b_{n₀})^{1/2}` satisfy, for
`n ≥ n₁ + 4`, `n₁ = n₀ + ⌈C₁ log(2 + M)⌉`,
`δ'_n ≤ C₂(Σ_{k=n₁}^n 3^{−(n−k)/4}(v'_k + δ'_k − δ'_n) + 3^{−(n−n₁)/4})`. Route: the integrated
div–curl inequality for `c'`, the normalized majorant bounds with polynomial remainders, the coarse
deviation above `n₀` for the scales `[n₀, n₁)`, `2(g j)^{1/2} ≤ g + j`, the absorption of `δ'_n²`
(`δ'_n ≤ ε ≤ ε₀`), and the choice of `C₁` making `C M^P 3^{−(n₁−n₀)/4} ≤ 1`. -/
theorem weak_input_normalized {d : ℕ} (hd : 2 ≤ d) :
    ∃ ε₀ C₁ C₂ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧ ∀ C₀ : ℝ, 1 ≤ C₀ → ∀ M : ℝ, 2 ≤ M → ∀ R : ℝ, 0 ≤ R →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (c : Ω → Edge d → ℝ) (hc : ∀ ω e, 0 < c ω e), (∀ e, Measurable fun ω => c ω e) →
        IsFiniteRangeLaw d M R μ c → ∀ a b : ℕ → ℝ,
        (∀ n i j, ∫ ω, triadicA c hc n ω i j ∂μ = a n * (1 : Matrix (Fin d) (Fin d) ℝ) i j ∧
          ∫ ω, triadicB c hc n ω i j ∂μ = b n * (1 : Matrix (Fin d) (Fin d) ℝ) i j) →
        ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ n₀ : ℕ, ⌈Real.logb 3 (C₀ * (R + 1))⌉₊ ≤ n₀ →
          a n₀ - (b n₀)⁻¹ ≤ ε / M →
          ∀ (c' : Ω → Edge d → ℝ) (hc' : ∀ ω e, 0 < c' ω e),
            (∀ ω e, c' ω e = c ω e / Real.sqrt (a n₀ / b n₀)) → ∀ a' b' : ℕ → ℝ,
            (∀ n i j,
              ∫ ω, triadicA c' hc' n ω i j ∂μ = a' n * (1 : Matrix (Fin d) (Fin d) ℝ) i j ∧
              ∫ ω, triadicB c' hc' n ω i j ∂μ = b' n * (1 : Matrix (Fin d) (Fin d) ℝ) i j) →
            ∀ n : ℕ, n₀ + ⌈C₁ * Real.log (2 + M)⌉₊ + 4 ≤ n →
              ENNReal.ofReal (a' n - (b' n)⁻¹) ≤ ENNReal.ofReal C₂ *
                (∑ k ∈ Finset.Icc (n₀ + ⌈C₁ * Real.log (2 + M)⌉₊) n,
                    ENNReal.ofReal ((3 : ℝ) ^ (-((1 / 4 : ℝ) * ((n : ℝ) - k)))) *
                      (coarseDeviation μ c' hc' a' b' k +
                        ENNReal.ofReal (a' k - (b' k)⁻¹ - (a' n - (b' n)⁻¹))) +
                  ENNReal.ofReal ((3 : ℝ) ^ (-((1 / 4 : ℝ) *
                    ((n : ℝ) - (n₀ + ⌈C₁ * Real.log (2 + M)⌉₊ : ℕ)))))) := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨m₀, CD, K, hCD, hK, hD2⟩ := exists_divCurl_integrated.{u_1} (d := d)
  obtain ⟨Cg, Cgr, Pg, hCg, hCgr, hG⟩ := exists_lintegral_gradMajorant_le_normalized.{u_1} hd
  obtain ⟨Cf, Cfr, Pf, hCf, hCfr, hJ⟩ := exists_lintegral_fluxMajorant_le_normalized.{u_1} hd
  obtain ⟨Cd₁, Cd₂, Pd, hCd₁, hCd₂, hV⟩ := exists_coarseDeviation_le_above_poly.{u_1} (d := d)
  obtain ⟨c₀, hc₀def⟩ : ∃ c₀ : ℝ, c₀ = (1 / 2 : ℝ) ^ d / 4 := ⟨_, rfl⟩
  have hc₀ : 0 < c₀ := by rw [hc₀def]; positivity
  obtain ⟨Cfin, hCfin0, hasm⟩ := exists_weak_input_constant (c₀ := c₀) (CD := CD) (K := K)
    (Cg := Cg) (Cf := Cf) (Cgr := Cgr) (Cfr := Cfr) (Cd₁ := Cd₁) (Cd₂ := Cd₂) (d := d) (m₀ := m₀)
    (Pg := Pg) (Pf := Pf) (Pd := Pd) hd1 hc₀ hCD hK hCg hCf hCgr hCfr hCd₁ hCd₂
  obtain ⟨ε₀, hε₀pos, hε₀1, hε₀c⟩ := exists_small_eps hc₀ hCD hCf
  obtain ⟨C₁, hC₁def⟩ : ∃ C₁ : ℝ, C₁ = 12 * ((Pg + Pf + Pd : ℕ) : ℝ) := ⟨_, rfl⟩
  refine ⟨ε₀, C₁, Cfin + (3 : ℝ) ^ ((1 / 4 : ℝ) * ((m₀ : ℝ) + 2)) + 1, hε₀pos, hε₀1, ?_⟩
  intro C₀ hC₀ M hM R hR Ω _ μ _ c hc hcm hlaw a b hab ε hε hεε₀ n₀ hn₀ hδ₀ c' hc' hcc' a' b'
    hab' n hn
  have hM1 : 1 ≤ M := by linarith
  have hε1 : ε ≤ 1 := hεε₀.trans hε₀1
  obtain ⟨hlaw', hcm', hmeans', hδ0', hb'pos, hant', hantb', hδε'⟩ :=
    normalized_conductance_facts hd1 hM hε1 μ c hc hcm hlaw a b hab n₀ hδ₀ c' hc' hcc' a' b' hab'
  have hRn : R < (3 : ℝ) ^ n₀ :=
    (lt_three_pow_ceil_logb hC₀ hR).trans_le (pow_le_pow_right₀ (by norm_num) hn₀)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌈C₁ * Real.log (2 + M)⌉₊ := ⟨_, rfl⟩
  rw [← hN] at hn ⊢
  obtain ⟨n₁, hn₁⟩ : ∃ n₁ : ℕ, n₁ = n₀ + N := ⟨_, rfl⟩
  rw [← hn₁] at hn ⊢
  have hn₁n : n₁ ≤ n := by omega
  have hn₀n : n₀ ≤ n := by omega
  by_cases hcase : n₁ + m₀ ≤ n ∧ m₀ + 2 ≤ n
  · obtain ⟨hA1, hA2⟩ := hcase
    have hp : (Pi.single (⟨0, by omega⟩ : Fin d) (1 : ℝ)) ⬝ᵥ
        (Pi.single (⟨0, by omega⟩ : Fin d) (1 : ℝ)) = 1 := by simp
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hmom : MomentBound μ c' (M ^ 2) 1 :=
      momentBound_of_isFiniteRangeLaw hcm' hlaw' (by norm_num) (one_le_momentExp d)
    have hmom4 : MomentBound μ c' (M ^ 2) (4 * ((d : ℝ) + 1)) :=
      momentBound_of_isFiniteRangeLaw hcm' hlaw' (by positivity)
        (mul_add_one_le_momentExp (by norm_num) d)
    have hgap := divCurl_gap_le_four_mul (hmeans' n (by omega)).2.2.1
      (hmeans' (n - m₀) (by omega)).2.2.2 (hantb' (Nat.sub_le n m₀)) (hant' (Nat.sub_le n m₀))
    have hD2' := hD2 μ c' hc' hcm' hlaw'.1 hmom a' b' hab' n hA2
      (Pi.single (⟨0, by omega⟩ : Fin d) (1 : ℝ)) hp (hb'pos n) (hδ0' n) hgap.1
    rw [← hc₀def] at hD2'
    have hM22 : 2 ≤ M ^ 2 := by
      have h4 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hM 2
      linarith
    have hGi := hG (M ^ 2) hM22 R hR μ c' hc' hcm' hlaw' a' b' hab' n₀ n hRn hn₀n hmeans'
      (Pi.single (⟨0, by omega⟩ : Fin d) (1 : ℝ)) hp
    have hJi := hJ (M ^ 2) hM22 R hR μ c' hc' hcm' hlaw' a' b' hab' n₀ n hRn hn₀n hmeans'
      (Pi.single (⟨0, by omega⟩ : Fin d) (1 : ℝ)) hp
    have hlowv : ∀ k, n₀ ≤ k → coarseDeviation μ c' hc' a' b' k ≤
        ENNReal.ofReal (Cd₁ * 2 ^ 2 + Cd₂ * (M ^ 2 * (1 + 2)) ^ Pd *
          (3 : ℝ) ^ (-((d : ℝ) * ((k - n₀ : ℕ) : ℝ)))) := by
      intro k hk
      obtain ⟨h1, h2, h3, h4⟩ := hmeans' k hk
      obtain ⟨g1, g2, g3, g4⟩ := hmeans' n₀ le_rfl
      exact hV (M ^ 2) 2 (one_le_pow₀ hM1) (by norm_num) μ c' hc' hcm' hlaw'.1 hlaw'.2.2.1 hmom4
        a' b' hab' n₀ k hRn hk (abs_le.2 ⟨by linarith, g2⟩) (abs_le.2 ⟨by linarith, g4⟩)
        (abs_le.2 ⟨by linarith, h2⟩) (abs_le.2 ⟨by linarith, h4⟩)
    have habs : ∀ P : ℕ, P ≤ Pg + Pf + Pd → (3 * M ^ 2) ^ P ≤ (3 : ℝ) ^ ((1 / 4 : ℝ) * N) := by
      intro P hP
      rw [hN]
      refine three_mul_sq_pow_le_three_rpow_ceil hM ?_
      have h : (P : ℝ) ≤ ((Pg + Pf + Pd : ℕ) : ℝ) := by exact_mod_cast hP
      rw [hC₁def]
      linarith
    have hfin := hasm (ε₀ := ε₀) (ε := ε) (M := M) (n₀ := n₀) (N := N) (n := n)
      (fun k => coarseDeviation μ c' hc' a' b' k) (fun k => a' k - (b' k)⁻¹) _ _ _ hM hε₀c hε₀1
      hεε₀ (habs Pg (by omega)) (habs Pf (by omega)) (habs Pd (by omega)) (by omega) hδ0' hδε'
      hlowv hD2' hgap.2 hGi hJi
    subst hn₁
    refine hfin.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    have : (0 : ℝ) ≤ (3 : ℝ) ^ ((1 / 4 : ℝ) * ((m₀ : ℝ) + 2)) := by positivity
    linarith
  · exact normalized_clause_of_near_scale (fun k => coarseDeviation μ c' hc' a' b' k)
      (fun k => a' k - (b' k)⁻¹) hCfin0 ((hδε' n hn₀n).trans hε1) hcase

end LatticeHC

end
