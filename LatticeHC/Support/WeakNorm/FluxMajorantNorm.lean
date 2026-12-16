import LatticeHC.Support.WeakNorm.FluxMajorantMean
import LatticeHC.Support.WeakNorm.GradMajorantMean
import LatticeHC.Support.WeakNorm.Maximal
import LatticeHC.Support.WeakNorm.PolyConst
import LatticeHC.Support.WeakNorm.ScaleSum

/-!
# The expected flux majorant for normalized means

If the scalar means lie in `[1/2, 2]` from a scale `n₀ > log₃ R` on, then `E J' ≤ C_d(Σ_{k=n₀}^n
3^{−(n−k)/2}(v_k + δ_k − δ_n) + δ_n²) + C M^P 3^{−(n−n₀)/4}` with `C_d`, `C`, `P` depending on `d`
only.
-/

open LatticeProb Matrix Finset MeasureTheory

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- The quarter-power weight `3^{−m/4}` is the `m`-th power of `3^{−1/4}`. -/
theorem three_rpow_neg_quarter_mul_natCast_eq_pow (m : ℕ) :
    (3 : ℝ) ^ (-((1 / 4 : ℝ) * (m : ℝ))) = ((3 : ℝ) ^ (-(1 / 4 : ℝ))) ^ m := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  ring_nf

/-- The weight `1/√3^m` is `3^{−m/2}`. -/
theorem inv_sqrt_three_pow_eq_rpow (m : ℕ) :
    (Real.sqrt 3 ^ m)⁻¹ = (3 : ℝ) ^ (-((1 / 2 : ℝ) * (m : ℝ))) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
    ← Real.rpow_neg (by norm_num)]

/-- The weight `3^{−(n−k)/2}` with the real exponent `n − k`. -/
theorem inv_sqrt_three_pow_sub_eq_rpow {n k : ℕ} (hkn : k ≤ n) :
    (Real.sqrt 3 ^ (n - k))⁻¹ = (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - k))) := by
  rw [inv_sqrt_three_pow_eq_rpow, Nat.cast_sub hkn]

/-- The weight `3^{−m/2}` is at most `(3^{−1/4})^m`. -/
theorem inv_sqrt_three_pow_le_pow (m : ℕ) :
    (Real.sqrt 3 ^ m)⁻¹ ≤ ((3 : ℝ) ^ (-(1 / 4 : ℝ))) ^ m := by
  rw [inv_sqrt_three_pow_eq_rpow, ← three_rpow_neg_quarter_mul_natCast_eq_pow]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

/-- The tail weight `1/√3^n` is at most `(3^{−1/4})^{n−ℓ}`. -/
theorem inv_sqrt_three_pow_le_pow_sub (n ℓ : ℕ) :
    (Real.sqrt 3 ^ n)⁻¹ ≤ ((3 : ℝ) ^ (-(1 / 4 : ℝ))) ^ (n - ℓ) := by
  refine (inv_sqrt_three_pow_le_pow n).trans ?_
  exact pow_le_pow_of_le_one (by positivity)
    (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)) (Nat.sub_le n ℓ)

/-- **The sum of the scale weights**: `∑_{k=ℓ}^n 3^{−(n−k)/2} ≤ 1/(1 − 3^{−1/4})`. -/
theorem sum_Icc_rpow_neg_half_le (ℓ n : ℕ) :
    ∑ k ∈ Finset.Icc ℓ n, (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - k))) ≤
      (1 - (3 : ℝ) ^ (-(1 / 4 : ℝ)))⁻¹ := by
  have hr0 : (0 : ℝ) ≤ (3 : ℝ) ^ (-(1 / 4 : ℝ)) := by positivity
  have hr1 : (3 : ℝ) ^ (-(1 / 4 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hterm : ∀ k ∈ Finset.Icc ℓ n, (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - k))) ≤
      ((3 : ℝ) ^ (-(1 / 4 : ℝ))) ^ (n - k) := by
    intro k hk
    have hkn : k ≤ n := (Finset.mem_Icc.1 hk).2
    rw [← inv_sqrt_three_pow_sub_eq_rpow hkn]
    exact inv_sqrt_three_pow_le_pow _
  refine (Finset.sum_le_sum hterm).trans ?_
  have h := sum_Ico_pow_sub_le hr0 hr1 (a := ℓ) (b := n + 1) (n := n) le_rfl
  rw [← Finset.Ico_add_one_right_eq_Icc]
  simpa only [Nat.sub_self, pow_zero, one_div] using h

/-- **The sum over scales for normalized means**: if the `k`-th term is at most
`K 3^{−(n−k)/2} V_k + 8 3^{−(n−k)/2} δ² + C₂ r^{n−ℓ} r^{k−ℓ}` for `k ≥ ℓ` and at most
`C₃ r^{n−ℓ} r^{ℓ−k}` for `k < ℓ` (`r = 3^{−1/4}`), the sum over `k ≤ n` is at most
`K Σ_{k ≥ ℓ} 3^{−(n−k)/2} V_k` plus a constant times `δ²` plus a constant times `r^{n−ℓ}`. -/
theorem sum_flux_summand_le_target {n ℓ : ℕ} (hℓn : ℓ ≤ n) {I V : ℕ → ENNReal}
    {K δ2 C₂ C₃ r : ℝ} (hr : r = (3 : ℝ) ^ (-(1 / 4 : ℝ))) (hK : 0 ≤ K) (hδ : 0 ≤ δ2)
    (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (hconc : ∀ k ∈ Finset.Icc ℓ n, I k ≤
      ENNReal.ofReal (K * (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - k)))) * V k +
        ENNReal.ofReal (8 * (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - k))) * δ2) +
        ENNReal.ofReal (C₂ * r ^ (n - ℓ) * r ^ (k - ℓ)))
    (hcrude : ∀ k ∈ Finset.range ℓ, I k ≤ ENNReal.ofReal (C₃ * r ^ (n - ℓ) * r ^ (ℓ - k))) :
    ∑ k ∈ Finset.range (n + 1), I k ≤
      ENNReal.ofReal K * ∑ k ∈ Finset.Icc ℓ n,
        ENNReal.ofReal ((3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - k)))) * V k +
      ENNReal.ofReal (8 * (1 - r)⁻¹ * δ2) +
      ENNReal.ofReal ((C₂ + C₃) * (1 - r)⁻¹ * r ^ (n - ℓ)) := by
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have hr1 : r < 1 := by
    rw [hr]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hG : 0 ≤ (1 - r)⁻¹ := inv_nonneg.2 (by linarith)
  have hw : ∀ k : ℕ, (0 : ℝ) ≤ (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - k))) :=
    fun k => Real.rpow_nonneg (by norm_num) _
  have hsplit : ∑ k ∈ Finset.range (n + 1), I k =
      ∑ k ∈ Finset.range ℓ, I k + ∑ k ∈ Finset.Icc ℓ n, I k := by
    rw [← Finset.sum_range_add_sum_Ico I (by omega : ℓ ≤ n + 1),
      Finset.Ico_add_one_right_eq_Icc]
  rw [hsplit]
  have hlow : ∑ k ∈ Finset.range ℓ, I k ≤
      ENNReal.ofReal (C₃ * (1 - r)⁻¹ * r ^ (n - ℓ)) := by
    refine (Finset.sum_le_sum hcrude).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ∑ k ∈ Finset.range ℓ, C₃ * r ^ (n - ℓ) * r ^ (ℓ - k)
        = C₃ * r ^ (n - ℓ) * ∑ k ∈ Finset.range ℓ, r ^ (ℓ - k) := by rw [Finset.mul_sum]
      _ ≤ C₃ * r ^ (n - ℓ) * (1 - r)⁻¹ := by
          gcongr
          have h := sum_Ico_pow_sub_le hr0 hr1 (a := 0) (b := ℓ) (n := ℓ) (Nat.le_succ ℓ)
          rw [← Finset.range_eq_Ico, Nat.add_sub_cancel_left, pow_one] at h
          refine h.trans ?_
          rw [← one_div]
          exact div_le_div_of_nonneg_right hr1.le (by linarith)
      _ = _ := by ring
  have hhigh : ∑ k ∈ Finset.Icc ℓ n, I k ≤
      ENNReal.ofReal K * ∑ k ∈ Finset.Icc ℓ n,
        ENNReal.ofReal ((3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - k)))) * V k +
      ENNReal.ofReal (8 * (1 - r)⁻¹ * δ2) +
      ENNReal.ofReal (C₂ * (1 - r)⁻¹ * r ^ (n - ℓ)) := by
    calc ∑ k ∈ Finset.Icc ℓ n, I k
        ≤ ∑ k ∈ Finset.Icc ℓ n,
          (ENNReal.ofReal (K * (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - k)))) * V k +
            ENNReal.ofReal (8 * (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - k))) * δ2) +
            ENNReal.ofReal (C₂ * r ^ (n - ℓ) * r ^ (k - ℓ))) := Finset.sum_le_sum hconc
      _ = ∑ k ∈ Finset.Icc ℓ n,
            ENNReal.ofReal (K * (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - k)))) * V k +
          ∑ k ∈ Finset.Icc ℓ n,
            ENNReal.ofReal (8 * (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - k))) * δ2) +
          ∑ k ∈ Finset.Icc ℓ n, ENNReal.ofReal (C₂ * r ^ (n - ℓ) * r ^ (k - ℓ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ ≤ _ := by
          refine add_le_add (add_le_add ?_ ?_) ?_
          · rw [Finset.mul_sum]
            refine le_of_eq (Finset.sum_congr rfl fun k _ => ?_)
            rw [ENNReal.ofReal_mul hK, mul_assoc]
          · rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => by have := hw k; positivity]
            refine ENNReal.ofReal_le_ofReal ?_
            calc ∑ k ∈ Finset.Icc ℓ n, 8 * (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - k))) * δ2
                = 8 * δ2 * ∑ k ∈ Finset.Icc ℓ n, (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - k))) := by
                  rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl fun k _ => by ring
              _ ≤ 8 * δ2 * (1 - r)⁻¹ := by
                  gcongr
                  rw [hr]
                  exact sum_Icc_rpow_neg_half_le ℓ n
              _ = _ := by ring
          · rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity]
            refine ENNReal.ofReal_le_ofReal ?_
            calc ∑ k ∈ Finset.Icc ℓ n, C₂ * r ^ (n - ℓ) * r ^ (k - ℓ)
                = C₂ * r ^ (n - ℓ) * ∑ k ∈ Finset.Icc ℓ n, r ^ (k - ℓ) := by rw [Finset.mul_sum]
              _ ≤ C₂ * r ^ (n - ℓ) * (1 - r)⁻¹ := by
                  gcongr
                  rw [← Finset.Ico_add_one_right_eq_Icc]
                  exact sum_Ico_pow_sub_left_le hr0 hr1 ℓ (n + 1)
              _ = _ := by ring
  calc ∑ k ∈ Finset.range ℓ, I k + ∑ k ∈ Finset.Icc ℓ n, I k
      ≤ ENNReal.ofReal (C₃ * (1 - r)⁻¹ * r ^ (n - ℓ)) +
        (ENNReal.ofReal K * ∑ k ∈ Finset.Icc ℓ n,
          ENNReal.ofReal ((3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - k)))) * V k +
        ENNReal.ofReal (8 * (1 - r)⁻¹ * δ2) +
        ENNReal.ofReal (C₂ * (1 - r)⁻¹ * r ^ (n - ℓ))) := add_le_add hlow hhigh
    _ = ENNReal.ofReal K * ∑ k ∈ Finset.Icc ℓ n,
          ENNReal.ofReal ((3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - k)))) * V k +
        ENNReal.ofReal (8 * (1 - r)⁻¹ * δ2) +
        (ENNReal.ofReal (C₂ * (1 - r)⁻¹ * r ^ (n - ℓ)) +
          ENNReal.ofReal (C₃ * (1 - r)⁻¹ * r ^ (n - ℓ))) := by ring
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 2
        ring

/-- **Combining the deviation and maximal bounds of one scale**: given `I ≤ W (2 I_avg + 4 I_mj)`,
`I_avg ≤ 2 v + α D + β`, `I_jd ≤ η D` and `I_mj ≤ γ I_jd + ε`, the scale term is at most
`W (4 + 2α + 4γη)(v + D) + 2 W β + 4 W ε`. -/
theorem scale_term_le_deviation_add_defect {I Iavg Imj Ijd v : ENNReal}
    {W α β γ η D ε : ℝ} (hW : 0 ≤ W) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hη : 0 ≤ η)
    (hD : 0 ≤ D)
    (hI : I ≤ ENNReal.ofReal W * (2 * Iavg + 4 * Imj))
    (hIavg : Iavg ≤ 2 * v + ENNReal.ofReal (α * D + β))
    (hIjd : Ijd ≤ ENNReal.ofReal (η * D))
    (hImj : Imj ≤ ENNReal.ofReal γ * Ijd + ENNReal.ofReal ε) :
    I ≤ ENNReal.ofReal (W * (4 + 2 * α + 4 * γ * η)) * (v + ENNReal.ofReal D) +
      ENNReal.ofReal (W * (2 * β)) + ENNReal.ofReal (W * (4 * ε)) := by
  have h2 : 2 * Iavg ≤ 4 * v + (ENNReal.ofReal (2 * α * D) + ENNReal.ofReal (2 * β)) := by
    calc 2 * Iavg ≤ 2 * (2 * v + ENNReal.ofReal (α * D + β)) := by gcongr
      _ = 4 * v + ENNReal.ofReal (2 * (α * D + β)) := by
          rw [← ENNReal.ofNat_mul_ofReal 2]
          ring
      _ = 4 * v + (ENNReal.ofReal (2 * α * D) + ENNReal.ofReal (2 * β)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 3
          ring
  have h4 : 4 * Imj ≤ ENNReal.ofReal (4 * γ * η * D) + ENNReal.ofReal (4 * ε) := by
    calc 4 * Imj ≤ 4 * (ENNReal.ofReal γ * Ijd + ENNReal.ofReal ε) := by gcongr
      _ ≤ 4 * (ENNReal.ofReal γ * ENNReal.ofReal (η * D) + ENNReal.ofReal ε) := by gcongr
      _ = ENNReal.ofReal (4 * γ * η * D) + ENNReal.ofReal (4 * ε) := by
          rw [mul_add, ← mul_assoc, ENNReal.ofNat_mul_ofReal 4, ENNReal.ofNat_mul_ofReal 4,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          ring
  have hK1 : 4 * v ≤ ENNReal.ofReal (4 + 2 * α + 4 * γ * η) * v := by
    refine mul_le_mul_left ?_ v
    rw [← ENNReal.ofReal_ofNat 4]
    have := mul_nonneg hγ hη
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hK2 : ENNReal.ofReal (2 * α * D) + ENNReal.ofReal (4 * γ * η * D) ≤
      ENNReal.ofReal (4 + 2 * α + 4 * γ * η) * ENNReal.ofReal D := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [mul_nonneg hα hD, mul_nonneg (mul_nonneg hγ hη) hD]
  calc I ≤ ENNReal.ofReal W * (2 * Iavg + 4 * Imj) := hI
    _ ≤ ENNReal.ofReal W * ((4 * v + (ENNReal.ofReal (2 * α * D) + ENNReal.ofReal (2 * β))) +
        (ENNReal.ofReal (4 * γ * η * D) + ENNReal.ofReal (4 * ε))) := by gcongr
    _ = ENNReal.ofReal W * ((4 * v + (ENNReal.ofReal (2 * α * D) +
          ENNReal.ofReal (4 * γ * η * D))) + ENNReal.ofReal (2 * β) + ENNReal.ofReal (4 * ε)) := by
        ring
    _ ≤ ENNReal.ofReal W * (ENNReal.ofReal (4 + 2 * α + 4 * γ * η) * (v + ENNReal.ofReal D) +
        ENNReal.ofReal (2 * β) + ENNReal.ofReal (4 * ε)) := by
        gcongr
        rw [mul_add]
        exact add_le_add hK1 hK2
    _ = _ := by
        rw [mul_add, mul_add, ← mul_assoc, ← ENNReal.ofReal_mul hW, ← ENNReal.ofReal_mul hW,
          ← ENNReal.ofReal_mul hW]

/-- The scale weight times the crude maximal factor is at most `r^s`, `r = 3^{−1/4}`. -/
theorem inv_sqrt_three_pow_mul_rpow_le_pow (d s : ℕ) :
    (Real.sqrt 3 ^ s)⁻¹ * (3 : ℝ) ^ ((d : ℝ) * (s : ℝ) / (4 * ((d : ℝ) + 1))) ≤
      ((3 : ℝ) ^ (-(1 / 4 : ℝ))) ^ s := by
  rw [inv_mul_eq_div]
  exact rpow_div_sqrt_three_pow_le d s

/-- The scale weight times the crude maximal factor and the concentration factor decays like
`r^{n−ℓ} r^{k−ℓ}` for `ℓ ≤ k ≤ n` (`r = 3^{−1/4}`). -/
theorem inv_sqrt_three_pow_mul_rpow_mul_rpow_le (d : ℕ) (hd : 1 ≤ d) (s t : ℕ) :
    (Real.sqrt 3 ^ s)⁻¹ * ((3 : ℝ) ^ ((d : ℝ) * (s : ℝ) / (4 * ((d : ℝ) + 1))) *
        (3 : ℝ) ^ (-((d : ℝ) * (t : ℝ) / 2))) ≤
      ((3 : ℝ) ^ (-(1 / 4 : ℝ))) ^ (s + t) * ((3 : ℝ) ^ (-(1 / 4 : ℝ))) ^ t := by
  have h1 := inv_sqrt_three_pow_mul_rpow_le_pow d s
  have h2 : (3 : ℝ) ^ (-((d : ℝ) * (t : ℝ) / 2)) ≤
      ((3 : ℝ) ^ (-(1 / 4 : ℝ))) ^ t * ((3 : ℝ) ^ (-(1 / 4 : ℝ))) ^ t := by
    rw [← pow_add, ← two_mul, ← three_rpow_neg_quarter_mul_natCast_eq_pow]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    push_cast
    nlinarith
  calc (Real.sqrt 3 ^ s)⁻¹ * ((3 : ℝ) ^ ((d : ℝ) * (s : ℝ) / (4 * ((d : ℝ) + 1))) *
        (3 : ℝ) ^ (-((d : ℝ) * (t : ℝ) / 2)))
      = ((Real.sqrt 3 ^ s)⁻¹ * (3 : ℝ) ^ ((d : ℝ) * (s : ℝ) / (4 * ((d : ℝ) + 1)))) *
        (3 : ℝ) ^ (-((d : ℝ) * (t : ℝ) / 2)) := by ring
    _ ≤ ((3 : ℝ) ^ (-(1 / 4 : ℝ))) ^ s *
        (((3 : ℝ) ^ (-(1 / 4 : ℝ))) ^ t * ((3 : ℝ) ^ (-(1 / 4 : ℝ))) ^ t) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = _ := by ring

/-- **The real bound on the deviation of one scale** for means in `[1/2, 2]`:
`2 (a_k − b_n⁻¹)² ≤ 6 (δ_k − δ_n) + 4 δ_n²`. -/
theorem two_mul_sq_sub_inv_le_flux {ak an bk bn : ℝ} (han : 1 / 2 ≤ an) (hak : ak ≤ 2)
    (hbn : 1 / 2 ≤ bn) (hbk : bn ≤ bk) (hank : an ≤ ak) :
    2 * (ak - bn⁻¹) ^ 2 ≤ 6 * (ak - bk⁻¹ - (an - bn⁻¹)) + 4 * (an - bn⁻¹) ^ 2 := by
  have hbn0 : 0 < bn := by linarith
  have h1 : bk⁻¹ ≤ bn⁻¹ := inv_anti₀ hbn0 hbk
  have hx0 : 0 ≤ ak - an := by linarith
  have hx1 : ak - an ≤ 3 / 2 := by linarith
  nlinarith [sq_nonneg (ak - an - (an - bn⁻¹)), mul_nonneg hx0 (sub_nonneg.2 hx1)]

/-- **The `k`-th term of the flux majorant for `ℓ ≤ k`** (normalized means: the deviation bound,
the mean of the additivity defect and the concentrated maximal bound combined): in the target form
`K 3^{−(n−k)/2}(v_k + δ_k − δ_n) + 8 · 3^{−(n−k)/2} δ_n² + 4 C r^{n−ℓ} r^{k−ℓ}`. -/
theorem flux_summand_le_conc {I Iavg Imj Ijd v : ENNReal} {d : ℕ} (hd : 1 ≤ d)
    {Cε ak an bk bn r : ℝ} {n k ℓ : ℕ} (hr : r = (3 : ℝ) ^ (-(1 / 4 : ℝ))) (hℓk : ℓ ≤ k)
    (hkn : k ≤ n) (hCε : 0 ≤ Cε) (han : 1 / 2 ≤ an) (hak : ak ≤ 2) (hbn : 1 / 2 ≤ bn)
    (hbk : bn ≤ bk) (hbk2 : bk ≤ 2) (hank : an ≤ ak)
    (hI : I ≤ ENNReal.ofReal ((Real.sqrt 3 ^ (n - k))⁻¹) * (2 * Iavg + 4 * Imj))
    (hIavg : Iavg ≤ 2 * v + ENNReal.ofReal (2 * (ak - bn⁻¹) ^ 2))
    (hIjd : Ijd ≤ ENNReal.ofReal (((ak - an) * 1 + (bk - bn) * (bn⁻¹ * bn⁻¹)) / 2))
    (hImj : Imj ≤ ENNReal.ofReal ((d : ℝ) * 2) * Ijd + ENNReal.ofReal (Cε *
      (3 : ℝ) ^ ((d : ℝ) * ((n - k : ℕ) : ℝ) / (4 * ((d : ℝ) + 1))) *
        (3 : ℝ) ^ (-((d : ℝ) * ((k - ℓ : ℕ) : ℝ) / 2)))) :
    I ≤ ENNReal.ofReal ((16 + 128 * d) * (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - k)))) *
        (v + ENNReal.ofReal (ak - bk⁻¹ - (an - bn⁻¹))) +
      ENNReal.ofReal (8 * (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - k))) * (an - bn⁻¹) ^ 2) +
      ENNReal.ofReal (4 * Cε * r ^ (n - ℓ) * r ^ (k - ℓ)) := by
  have hbn0 : 0 < bn := by linarith
  have hbk0 : 0 < bk := by linarith
  have hD0 : 0 ≤ ak - bk⁻¹ - (an - bn⁻¹) := by
    have : bk⁻¹ ≤ bn⁻¹ := inv_anti₀ hbn0 hbk
    linarith
  have hIavg' : Iavg ≤ 2 * v + ENNReal.ofReal (6 * (ak - bk⁻¹ - (an - bn⁻¹)) +
      4 * (an - bn⁻¹) ^ 2) :=
    hIavg.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal
      (two_mul_sq_sub_inv_le_flux han hak hbn hbk hank)))
  have hIjd' : Ijd ≤ ENNReal.ofReal (16 * (ak - bk⁻¹ - (an - bn⁻¹))) := by
    refine hIjd.trans (ENNReal.ofReal_le_ofReal ?_)
    have h := defect_mean_le_pow_four_mul (M := 2) (ak := ak) (an := an) (bk := bk) (bn := bn)
      (by norm_num) (by linarith) hbk (by linarith) hank
    linarith
  have hW : 0 ≤ (Real.sqrt 3 ^ (n - k))⁻¹ := by positivity
  have hε : 0 ≤ Cε * (3 : ℝ) ^ ((d : ℝ) * ((n - k : ℕ) : ℝ) / (4 * ((d : ℝ) + 1))) *
      (3 : ℝ) ^ (-((d : ℝ) * ((k - ℓ : ℕ) : ℝ) / 2)) := by positivity
  have hmain := scale_term_le_deviation_add_defect (α := 6) (β := 4 * (an - bn⁻¹) ^ 2)
    (γ := (d : ℝ) * 2) (η := 16) hW (by norm_num) (by positivity) (by positivity) (by norm_num)
    hD0 hI hIavg' hIjd' hImj
  rw [inv_sqrt_three_pow_sub_eq_rpow hkn] at hmain
  refine hmain.trans (add_le_add (add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    (ENNReal.ofReal_le_ofReal ?_)) (ENNReal.ofReal_le_ofReal ?_))
  · refine le_of_eq ?_
    ring
  · refine le_of_eq ?_
    ring
  · have h := inv_sqrt_three_pow_mul_rpow_mul_rpow_le d hd (n - k) (k - ℓ)
    have hs : n - k + (k - ℓ) = n - ℓ := by omega
    rw [hs, ← hr] at h
    rw [← inv_sqrt_three_pow_sub_eq_rpow hkn]
    calc (Real.sqrt 3 ^ (n - k))⁻¹ * (4 * (Cε * (3 : ℝ) ^ ((d : ℝ) * ((n - k : ℕ) : ℝ) /
            (4 * ((d : ℝ) + 1))) * (3 : ℝ) ^ (-((d : ℝ) * ((k - ℓ : ℕ) : ℝ) / 2))))
        = (4 * Cε) * ((Real.sqrt 3 ^ (n - k))⁻¹ * ((3 : ℝ) ^ ((d : ℝ) * ((n - k : ℕ) : ℝ) /
            (4 * ((d : ℝ) + 1))) * (3 : ℝ) ^ (-((d : ℝ) * ((k - ℓ : ℕ) : ℝ) / 2)))) := by ring
      _ ≤ (4 * Cε) * (r ^ (n - ℓ) * r ^ (k - ℓ)) := by gcongr
      _ = _ := by ring

/-- **The `k`-th term of the flux majorant for `k ≤ ℓ`** (crude bounds): given
`I ≤ W (2 I_avg + 4 I_mj)`, `I_avg ≤ A` and `I_mj ≤ C 3^{d(n−k)/(4(d+1))}`, the term is at most
`(2A + 4C) r^{n−ℓ} r^{ℓ−k}`. -/
theorem flux_summand_le_crude {I Iavg Imj : ENNReal} {d : ℕ} {A Cx r : ℝ} {n k ℓ : ℕ}
    (hr : r = (3 : ℝ) ^ (-(1 / 4 : ℝ))) (hkℓ : k ≤ ℓ) (hℓn : ℓ ≤ n) (hA : 0 ≤ A)
    (hCx : 0 ≤ Cx)
    (hI : I ≤ ENNReal.ofReal ((Real.sqrt 3 ^ (n - k))⁻¹) * (2 * Iavg + 4 * Imj))
    (hIavg : Iavg ≤ ENNReal.ofReal A)
    (hImj : Imj ≤ ENNReal.ofReal (Cx *
      (3 : ℝ) ^ ((d : ℝ) * ((n - k : ℕ) : ℝ) / (4 * ((d : ℝ) + 1))))) :
    I ≤ ENNReal.ofReal ((2 * A + 4 * Cx) * r ^ (n - ℓ) * r ^ (ℓ - k)) := by
  have hW : 0 ≤ (Real.sqrt 3 ^ (n - k))⁻¹ := by positivity
  have hE : 1 ≤ (3 : ℝ) ^ ((d : ℝ) * ((n - k : ℕ) : ℝ) / (4 * ((d : ℝ) + 1))) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  calc I ≤ ENNReal.ofReal ((Real.sqrt 3 ^ (n - k))⁻¹) * (2 * Iavg + 4 * Imj) := hI
    _ ≤ ENNReal.ofReal ((Real.sqrt 3 ^ (n - k))⁻¹) * (2 * ENNReal.ofReal A +
        4 * ENNReal.ofReal (Cx * (3 : ℝ) ^ ((d : ℝ) * ((n - k : ℕ) : ℝ) /
          (4 * ((d : ℝ) + 1))))) := by gcongr
    _ = ENNReal.ofReal ((Real.sqrt 3 ^ (n - k))⁻¹ * (2 * A + 4 * (Cx * (3 : ℝ) ^
          ((d : ℝ) * ((n - k : ℕ) : ℝ) / (4 * ((d : ℝ) + 1)))))) := by
        rw [ENNReal.ofNat_mul_ofReal 2, ENNReal.ofNat_mul_ofReal 4,
          ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hW]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hP : (Real.sqrt 3 ^ (n - k))⁻¹ * (3 : ℝ) ^ ((d : ℝ) * ((n - k : ℕ) : ℝ) /
            (4 * ((d : ℝ) + 1))) ≤ r ^ (n - ℓ) * r ^ (ℓ - k) := by
          refine (inv_sqrt_three_pow_mul_rpow_le_pow d (n - k)).trans (le_of_eq ?_)
          have hs : n - k = (n - ℓ) + (ℓ - k) := by omega
          rw [hr, ← pow_add, ← hs]
        have hc₀ : 0 ≤ 2 * A := by positivity
        have h5 := mul_add_mul_le_of_one_le hW hE hc₀ (by positivity : 0 ≤ 4 * Cx) hP
        calc (Real.sqrt 3 ^ (n - k))⁻¹ * (2 * A + 4 * (Cx * (3 : ℝ) ^
              ((d : ℝ) * ((n - k : ℕ) : ℝ) / (4 * ((d : ℝ) + 1)))))
            = (Real.sqrt 3 ^ (n - k))⁻¹ * (2 * A + 4 * Cx * (3 : ℝ) ^
              ((d : ℝ) * ((n - k : ℕ) : ℝ) / (4 * ((d : ℝ) + 1)))) := by ring
          _ ≤ (2 * A + 4 * Cx) * (r ^ (n - ℓ) * r ^ (ℓ - k)) := h5
          _ = _ := by ring

/-- **The expected flux majorant is at most the sum over scales of the weighted expectations of
its terms**, plus the expected tail: Tonelli on the finite sum over scales. -/
theorem lintegral_fluxMajorant_le_sum_scales {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {c : Ω → Edge d → ℝ} (hc : ∀ ω e, 0 < c ω e)
    (hcm : ∀ e, Measurable fun ω => c ω e) (n : ℕ) (p q : Fin d → ℝ) :
    ∫⁻ ω, ENNReal.ofReal (fluxMajorant (c ω) (hc ω) n p q) ∂μ ≤
      ∑ k ∈ Finset.range (n + 1), ENNReal.ofReal ((Real.sqrt 3 ^ (n - k))⁻¹) *
        (2 * ∫⁻ ω, ENNReal.ofReal (((triadicIndex d (n - k)).card : ℝ)⁻¹ *
            ∑ y ∈ triadicIndex d (n - k),
              (q - coarseA (c ω) (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc ω e) *ᵥ p) ⬝ᵥ
                (q - coarseA (c ω) (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc ω e) *ᵥ p)) ∂μ +
          4 * ∫⁻ ω, ENNReal.ofReal (maxTraceA (c ω) (hc ω) n k *
            jDefect (c ω) (hc ω) n k p q) ∂μ) +
        ∫⁻ ω, ENNReal.ofReal
          (((edgesOf (0 : Site d) (3 ^ n)).sup fun e => (c ω e).toNNReal : NNReal) *
            (2 * jValue (c ω) 0 (3 ^ n) (fun e _ => hc ω e) p q) / (3 : ℝ) ^ n) ∂μ := by
  unfold fluxMajorant
  refine le_trans (lintegral_ofReal_sum_add_le (Finset.range (n + 1)) ?_ ?_) ?_
  · intro k _
    refine Measurable.div_const (Measurable.add ?_ ?_) _
    · exact measurable_const.mul (measurable_avg_flux_deviation hc hcm n k p q)
    · exact (measurable_const.mul (measurable_maxTraceA hcm hc n k)).mul
        (measurable_jDefect hcm hc n k p q)
  · refine Measurable.div_const (Measurable.mul ?_ ?_) _
    · refine Measurable.coe_nnreal_real (measurable_finset_sup_nnreal _ fun e _ => ?_)
      exact Measurable.real_toNNReal (hcm e)
    · exact measurable_const.mul (measurable_jValue_cube hcm hc _ _ p q)
  · refine add_le_add (Finset.sum_le_sum fun k _ => ?_) le_rfl
    exact lintegral_ofReal_summand_le (A := fun ω => ((triadicIndex d (n - k)).card : ℝ)⁻¹ *
        ∑ y ∈ triadicIndex d (n - k),
          (q - coarseA (c ω) (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc ω e) *ᵥ p) ⬝ᵥ
            (q - coarseA (c ω) (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc ω e) *ᵥ p))
      (mt := fun ω => maxTraceA (c ω) (hc ω) n k) (jd := fun ω => jDefect (c ω) (hc ω) n k p q)
      ((measurable_maxTraceA hcm hc n k).mul (measurable_jDefect hcm hc n k p q))
      (by positivity)

/-- The `k`-th summand of the scale sum bounding the expected flux majorant at `(p, q)`:
`3^{−(n−k)/2}` times (twice the expected average deviation of the coarse matrices from `q` plus
four times the expected maximal trace times additivity defect), the terms of
`lintegral_fluxMajorant_le_sum_scales`. -/
private def fluxScaleTerm {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (c : Ω → Edge d → ℝ) (hc : ∀ ω e, 0 < c ω e) (n : ℕ) (p q : Fin d → ℝ) (k : ℕ) : ENNReal :=
  ENNReal.ofReal ((Real.sqrt 3 ^ (n - k))⁻¹) *
    (2 * ∫⁻ ω, ENNReal.ofReal (((triadicIndex d (n - k)).card : ℝ)⁻¹ *
        ∑ y ∈ triadicIndex d (n - k),
          (q - coarseA (c ω) (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc ω e) *ᵥ p) ⬝ᵥ
            (q - coarseA (c ω) (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc ω e) *ᵥ p)) ∂μ +
      4 * ∫⁻ ω, ENNReal.ofReal (maxTraceA (c ω) (hc ω) n k * jDefect (c ω) (hc ω) n k p q) ∂μ)

/-- If `b ≥ 1/2` then `b⁻¹ ≤ 2`. -/
private theorem inv_le_two_of_half_le {b : ℝ} (hb : 1 / 2 ≤ b) : b⁻¹ ≤ 2 := by
  have hb0 : 0 < b := by linarith
  rw [inv_le_comm₀ hb0 (by norm_num)]
  linarith

/-- For a unit vector `p`, the vector `q = b⁻¹ p` has `|q|² = b⁻¹ b⁻¹`. -/
private theorem inv_smul_dotProduct_self {b : ℝ} {p : Fin d → ℝ} (hp : p ⬝ᵥ p = 1) :
    (b⁻¹ • p) ⬝ᵥ (b⁻¹ • p) = b⁻¹ * b⁻¹ := by
  rw [smul_dotProduct, dotProduct_smul, hp, smul_eq_mul, smul_eq_mul, mul_one]

/-- For a unit vector `p` and `b ≥ 1/2`, the vector `q = b⁻¹ p` has `|q|² ≤ 4`. -/
private theorem inv_smul_dotProduct_self_le_four {b : ℝ} {p : Fin d → ℝ} (hb : 1 / 2 ≤ b)
    (hp : p ⬝ᵥ p = 1) : (b⁻¹ • p) ⬝ᵥ (b⁻¹ • p) ≤ 4 := by
  have hb0 : 0 < b := by linarith
  have hbinv := inv_le_two_of_half_le hb
  have hnn : 0 ≤ b⁻¹ := inv_nonneg.2 hb0.le
  rw [inv_smul_dotProduct_self hp]
  nlinarith

/-- **The expected tail of the flux majorant decays like `r^{n−ℓ}`**, `r = 3^{−1/4}`: for
`|p|² ≤ 1`, `|q|² ≤ 4` and `M ≥ 2` the expected tail `sup c · 2 J / 3^n` is at most
`C M² r^{n−ℓ}` with `C` depending on `d` only (the polynomial tail bound
`exists_lintegral_tail_le_poly` and `3^{−n/2} ≤ r^{n−ℓ}`). -/
private theorem exists_lintegral_fluxTail_le_pow :
    ∃ Ct : ℝ, 0 ≤ Ct ∧ ∀ r : ℝ, r = (3 : ℝ) ^ (-(1 / 4 : ℝ)) → ∀ M : ℝ, 2 ≤ M → ∀ R : ℝ,
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (c : Ω → Edge d → ℝ) (hc : ∀ ω e, 0 < c ω e), (∀ e, Measurable fun ω => c ω e) →
        IsFiniteRangeLaw d M R μ c → ∀ (n ℓ : ℕ) (p q : Fin d → ℝ), p ⬝ᵥ p ≤ 1 → q ⬝ᵥ q ≤ 4 →
        ∫⁻ ω, ENNReal.ofReal
          (((edgesOf (0 : Site d) (3 ^ n)).sup fun e => (c ω e).toNNReal : NNReal) *
            (2 * jValue (c ω) 0 (3 ^ n) (fun e _ => hc ω e) p q) / (3 : ℝ) ^ n) ∂μ ≤
          ENNReal.ofReal (Ct * M ^ 2 * r ^ (n - ℓ)) := by
  obtain ⟨Ct, hCt0, hCt⟩ := exists_lintegral_tail_le_poly.{u_1} (d := d)
  refine ⟨5 * Ct, by positivity, ?_⟩
  intro r hr M hM R Ω _ μ _ c hc hcm hlaw n ℓ p q hp hq
  have hmom2 : MomentBound μ c M 2 := momentBound_of_isFiniteRangeLaw hcm hlaw (by norm_num)
    (le_trans (by norm_num) (le_momentExp d))
  have hmomr : MomentBound μ c M (2 * ((d : ℝ) + 1)) :=
    momentBound_of_isFiniteRangeLaw hcm hlaw (by positivity)
      (mul_add_one_le_momentExp (by norm_num) d)
  have htail := (hCt M 4 (by linarith) (by norm_num) μ c hc hcm hmom2 hmomr n p q hp hq).2
  refine htail.trans (ENNReal.ofReal_le_ofReal ?_)
  have h := inv_sqrt_three_pow_le_pow_sub n ℓ
  rw [← hr] at h
  rw [div_eq_mul_inv]
  calc Ct * M ^ 2 * (1 + 4) * (Real.sqrt 3 ^ n)⁻¹ ≤ Ct * M ^ 2 * (1 + 4) * r ^ (n - ℓ) := by
        gcongr
    _ = _ := by ring

/-- **The scale terms below the cutoff are crude**: for `k < n₀ ≤ n`, a unit vector `p`, and
`b_n ≥ 1/2`, the `k`-th summand at `q = b_n⁻¹ p` is at most `C M² r^{n−n₀} r^{n₀−k}`,
`r = 3^{−1/4}`, with `C` depending on `d` only (the deviation bound `coarseDeviation_le`, the
crude maximal bound `exists_lintegral_maxTrace_mul_jDefect_le_poly` and `flux_summand_le_crude`). -/
private theorem exists_fluxScaleTerm_le_crude (hd : 1 ≤ d) :
    ∃ Cx : ℝ, 0 ≤ Cx ∧ ∀ r : ℝ, r = (3 : ℝ) ^ (-(1 / 4 : ℝ)) → ∀ M : ℝ, 2 ≤ M → ∀ R : ℝ,
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (c : Ω → Edge d → ℝ) (hc : ∀ ω e, 0 < c ω e), (∀ e, Measurable fun ω => c ω e) →
        IsFiniteRangeLaw d M R μ c → ∀ a b : ℕ → ℝ,
        (∀ n i j, ∫ ω, triadicA c hc n ω i j ∂μ = a n * (1 : Matrix (Fin d) (Fin d) ℝ) i j ∧
          ∫ ω, triadicB c hc n ω i j ∂μ = b n * (1 : Matrix (Fin d) (Fin d) ℝ) i j) →
        ∀ (n₀ n : ℕ), n₀ ≤ n → 1 / 2 ≤ b n → ∀ p : Fin d → ℝ, p ⬝ᵥ p = 1 →
        ∀ k ∈ Finset.range n₀, fluxScaleTerm μ c hc n p ((b n)⁻¹ • p) k ≤
          ENNReal.ofReal (Cx * M ^ 2 * r ^ (n - n₀) * r ^ (n₀ - k)) := by
  obtain ⟨Cx, hCx0, hCx⟩ := exists_lintegral_maxTrace_mul_jDefect_le_poly.{u_1} (d := d)
  refine ⟨16 * (d : ℝ) ^ 2 + 20 + 20 * Cx, by positivity, ?_⟩
  intro r hr M hM R Ω _ μ _ c hc hcm hlaw a b hab n₀ n hn₀n hbn p hp k hk
  have hM1 : 1 ≤ M := by linarith
  have hM0 : 0 < M := by linarith
  have hmom2 : MomentBound μ c M 2 := momentBound_of_isFiniteRangeLaw hcm hlaw (by norm_num)
    (le_trans (by norm_num) (le_momentExp d))
  have hmom4 : MomentBound μ c M (4 * ((d : ℝ) + 1)) :=
    momentBound_of_isFiniteRangeLaw hcm hlaw (by positivity)
      (mul_add_one_le_momentExp (by norm_num) d)
  obtain ⟨hbound, -, -⟩ :=
    scalar_means_bounds_and_antitone_of_eq_mul_one hd hM0 μ c hc hcm hlaw a b hab
  have hbd : ∀ k, |a k| ≤ M ∧ |b k| ≤ M := by
    intro k
    obtain ⟨h1, h2, h3, h4, -⟩ := hbound k
    have hM' : 0 < M⁻¹ := inv_pos.2 hM0
    exact ⟨abs_le.2 ⟨by linarith, h2⟩, abs_le.2 ⟨by linarith, h4⟩⟩
  have hp1 : p ⬝ᵥ p ≤ 1 := hp.le
  have hq4 := inv_smul_dotProduct_self_le_four hbn hp
  have hbn0 : 0 < b n := by linarith
  have hbinv := inv_le_two_of_half_le hbn
  have hkℓ : k < n₀ := Finset.mem_range.1 hk
  have hkn : k ≤ n := by omega
  obtain ⟨hk1, hk2, hk3, hk4, -⟩ := hbound k
  have hdev := (lintegral_avg_deviation_le hc hcm hlaw.1 a b (n := n) (k := k) p hp).2
  have hmj := (hCx M 4 hM1 (by norm_num) μ c hc hcm hmom2 hmom4 n k p ((b n)⁻¹ • p) hkn hp1
    hq4).2
  have hv := coarseDeviation_le hc hcm hmom2 (fun k => (hbd k).1) (fun k => (hbd k).2) k
  have hM' : 0 < M⁻¹ := inv_pos.2 hM0
  have hsq : (a k - (b n)⁻¹) ^ 2 ≤ M ^ 2 := by
    have : 0 < (b n)⁻¹ := inv_pos.2 hbn0
    exact sq_le_sq' (by linarith) (by linarith)
  have hIavg : 2 * coarseDeviation μ c hc a b k + ENNReal.ofReal (2 * (a k - (b n)⁻¹) ^ 2) ≤
      ENNReal.ofReal (2 * (2 * (2 * ((d : ℝ) * M) ^ 2 + 2 * M ^ 2)) + 2 * M ^ 2) := by
    calc 2 * coarseDeviation μ c hc a b k + ENNReal.ofReal (2 * (a k - (b n)⁻¹) ^ 2)
        ≤ 2 * ENNReal.ofReal (2 * (2 * ((d : ℝ) * M) ^ 2 + 2 * M ^ 2)) +
          ENNReal.ofReal (2 * M ^ 2) :=
          add_le_add (by gcongr) (ENNReal.ofReal_le_ofReal (by linarith))
      _ = _ := by
          rw [ENNReal.ofNat_mul_ofReal 2, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine (flux_summand_le_crude hr hkℓ.le hn₀n (by positivity) (by positivity) le_rfl
    (hdev.trans hIavg) hmj).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  ring

/-- **The scale terms above the cutoff are concentrated**: for `n₀ ≤ k ≤ n` with scalar means in
`[1/2, 2]` from `n₀ > log₃ R` on, the `k`-th summand at `q = b_n⁻¹ p` is at most
`K 3^{−(n−k)/2}(v_k + δ_k − δ_n) + 8 · 3^{−(n−k)/2} δ_n² + C M^P r^{n−n₀} r^{k−n₀}`,
`K = 16 + 128 d`, `r = 3^{−1/4}`, with `C`, `P` depending on `d` only (the deviation bound
`lintegral_avg_deviation_le`, the mean of the additivity defect `exists_jDefect_moments`, the
concentrated maximal bound `exists_lintegral_maxTrace_mul_jDefect_le_conc_poly` and
`flux_summand_le_conc`). -/
private theorem exists_fluxScaleTerm_le_conc (hd : 1 ≤ d) :
    ∃ Cc : ℝ, ∃ P : ℕ, 0 ≤ Cc ∧ ∀ r : ℝ, r = (3 : ℝ) ^ (-(1 / 4 : ℝ)) → ∀ M : ℝ, 2 ≤ M →
      ∀ R : ℝ, ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (c : Ω → Edge d → ℝ) (hc : ∀ ω e, 0 < c ω e), (∀ e, Measurable fun ω => c ω e) →
        IsFiniteRangeLaw d M R μ c → ∀ a b : ℕ → ℝ,
        (∀ n i j, ∫ ω, triadicA c hc n ω i j ∂μ = a n * (1 : Matrix (Fin d) (Fin d) ℝ) i j ∧
          ∫ ω, triadicB c hc n ω i j ∂μ = b n * (1 : Matrix (Fin d) (Fin d) ℝ) i j) →
        ∀ (n₀ n : ℕ), R < (3 : ℝ) ^ n₀ → n₀ ≤ n →
        (∀ k, n₀ ≤ k → 1 / 2 ≤ a k ∧ a k ≤ 2 ∧ 1 / 2 ≤ b k ∧ b k ≤ 2) →
        ∀ p : Fin d → ℝ, p ⬝ᵥ p = 1 → ∀ k ∈ Finset.Icc n₀ n,
        fluxScaleTerm μ c hc n p ((b n)⁻¹ • p) k ≤
          ENNReal.ofReal ((16 + 128 * (d : ℝ)) * (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - k)))) *
            (coarseDeviation μ c hc a b k + ENNReal.ofReal (a k - (b k)⁻¹ - (a n - (b n)⁻¹))) +
          ENNReal.ofReal (8 * (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - k))) *
            (a n - (b n)⁻¹) ^ 2) +
          ENNReal.ofReal (Cc * M ^ P * r ^ (n - n₀) * r ^ (k - n₀)) := by
  obtain ⟨Cc, Pc, hCc0, hCc⟩ :=
    exists_lintegral_maxTrace_mul_jDefect_le_conc_poly.{u_1} (d := d)
  refine ⟨4 * Cc * 15 ^ Pc, Pc, by positivity, ?_⟩
  intro r hr M hM R Ω _ μ _ c hc hcm hlaw a b hab n₀ n hRn hn₀n hmeans p hp k hk
  have hM1 : 1 ≤ M := by linarith
  have hM0 : 0 < M := by linarith
  have hmom1 : MomentBound μ c M 1 := momentBound_of_isFiniteRangeLaw hcm hlaw (by norm_num)
    (one_le_momentExp d)
  have hmom2 : MomentBound μ c M 2 := momentBound_of_isFiniteRangeLaw hcm hlaw (by norm_num)
    (le_trans (by norm_num) (le_momentExp d))
  have hmom4 : MomentBound μ c M (4 * ((d : ℝ) + 1)) :=
    momentBound_of_isFiniteRangeLaw hcm hlaw (by positivity)
      (mul_add_one_le_momentExp (by norm_num) d)
  obtain ⟨-, hant, hantb⟩ :=
    scalar_means_bounds_and_antitone_of_eq_mul_one hd hM0 μ c hc hcm hlaw a b hab
  have hp1 : p ⬝ᵥ p ≤ 1 := hp.le
  obtain ⟨hn1, hn2, hn3, hn4⟩ := hmeans n hn₀n
  have hq := inv_smul_dotProduct_self (b := b n) hp
  have hq4 := inv_smul_dotProduct_self_le_four hn3 hp
  have hbinv := inv_le_two_of_half_le hn3
  have hbn0 : 0 < b n := by linarith
  obtain ⟨Cj, hCj0, hCj⟩ := exists_jDefect_moments.{u_1} (d := d) M 4 hM1 (by norm_num)
  obtain ⟨hℓk, hkn⟩ := Finset.mem_Icc.1 hk
  obtain ⟨hk1, hk2, hk3, hk4⟩ := hmeans k hℓk
  obtain ⟨hn₀1, hn₀2, hn₀3, hn₀4⟩ := hmeans n₀ le_rfl
  have hdev := (lintegral_avg_deviation_le hc hcm hlaw.1 a b (n := n) (k := k) p hp).2
  have hmj := (hCc M 4 2 hM1 (by norm_num) (by norm_num) μ c hc hcm hlaw.1 hlaw.2.2.1 hmom2
    hmom4 a b hab n k n₀ p ((b n)⁻¹ • p)
    ⟨abs_le.2 ⟨by linarith, hn₀2⟩, abs_le.2 ⟨by linarith, hn₀4⟩⟩ hRn hℓk hkn hp1 hq4).2
  obtain ⟨hint, hmean, -⟩ := hCj μ c hc hcm hlaw.1 hmom1 hmom2 a b hab n k p ((b n)⁻¹ • p)
    hkn hp1 hq4
  have hjd : ∫⁻ ω, ENNReal.ofReal (jDefect (c ω) (hc ω) n k p ((b n)⁻¹ • p)) ∂μ ≤
      ENNReal.ofReal (((a k - a n) * 1 + (b k - b n) * ((b n)⁻¹ * (b n)⁻¹)) / 2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun ω => jDefect_nonneg (c ω) (hc ω) hkn _ _), hmean, hp, hq]
  have h := flux_summand_le_conc hd hr hℓk hkn (by positivity) hn1 hk2 hn3 (hantb hkn) hk4
    (hant hkn) le_rfl hdev hjd hmj
  have hCε : 4 * (Cc * (M * (1 + 4) * (1 + 2)) ^ Pc) = 4 * Cc * 15 ^ Pc * M ^ Pc := by
    rw [show M * (1 + 4) * (1 + 2) = 15 * M by ring, mul_pow]
    ring
  rw [hCε] at h
  exact h

/-- **Absorbing the constants of the flux majorant bound**: the four parts
`K W + 8 G δ² + (C_c M^P + C_x M²) G ρ + C_t M² ρ` are at most
`max(K, 8G)(W + δ²) + ((C_c + C_x) G + C_t) M^{P+2} ρ` for `M ≥ 1`. -/
private theorem ofReal_flux_parts_le {W : ENNReal} {K G δ2 Cc Cx Ct M ρ : ℝ} {P : ℕ}
    (hK : 0 ≤ K) (hG : 0 ≤ G) (hδ : 0 ≤ δ2) (hCc : 0 ≤ Cc) (hCx : 0 ≤ Cx) (hCt : 0 ≤ Ct)
    (hM : 1 ≤ M) (hρ : 0 ≤ ρ) :
    ENNReal.ofReal K * W + ENNReal.ofReal (8 * G * δ2) +
        ENNReal.ofReal ((Cc * M ^ P + Cx * M ^ 2) * G * ρ) + ENNReal.ofReal (Ct * M ^ 2 * ρ) ≤
      ENNReal.ofReal (max K (8 * G)) * (W + ENNReal.ofReal δ2) +
        ENNReal.ofReal (((Cc + Cx) * G + Ct) * M ^ (P + 2) * ρ) := by
  have hM0 : 0 ≤ M := by linarith
  have hMP : M ^ P ≤ M ^ (P + 2) := pow_le_pow_right₀ hM (by omega)
  have hM2 : M ^ 2 ≤ M ^ (P + 2) := pow_le_pow_right₀ hM (by omega)
  have hZ : ENNReal.ofReal ((Cc * M ^ P + Cx * M ^ 2) * G * ρ) +
      ENNReal.ofReal (Ct * M ^ 2 * ρ) ≤
      ENNReal.ofReal (((Cc + Cx) * G + Ct) * M ^ (P + 2) * ρ) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : Cc * M ^ P * G ≤ Cc * M ^ (P + 2) * G := by gcongr
    have e2 : Cx * M ^ 2 * G ≤ Cx * M ^ (P + 2) * G := by gcongr
    have e3 : Ct * M ^ 2 ≤ Ct * M ^ (P + 2) := by gcongr
    calc _ = (Cc * M ^ P * G + Cx * M ^ 2 * G + Ct * M ^ 2) * ρ := by ring
      _ ≤ (Cc * M ^ (P + 2) * G + Cx * M ^ (P + 2) * G + Ct * M ^ (P + 2)) * ρ :=
          mul_le_mul_of_nonneg_right (add_le_add (add_le_add e1 e2) e3) hρ
      _ = _ := by ring
  have h8 : ENNReal.ofReal (8 * G * δ2) ≤
      ENNReal.ofReal (max K (8 * G)) * ENNReal.ofReal δ2 := by
    rw [← ENNReal.ofReal_mul (le_max_of_le_left hK)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) hδ)
  have hK' : ENNReal.ofReal K * W ≤ ENNReal.ofReal (max K (8 * G)) * W :=
    mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) le_rfl
  rw [add_assoc]
  refine (add_le_add (add_le_add hK' h8) hZ).trans (le_of_eq ?_)
  rw [mul_add]

/-- **The expected flux majorant for normalized means**: if the scalar means lie in `[1/2, 2]` from
the scale `n₀ > log₃ R` on, then `E J' ≤ C_d(Σ_{k=n₀}^n 3^{−(n−k)/2}(v_k + δ_k − δ_n) + δ_n²) + C
M^P 3^{−(n−n₀)/4}`, with `C_d`, `C`, `P` depending on `d` only (`(a_k − b_n^{-1})² ≤ 2(a_k − a_n)² +
2δ_n²`, the concentrated maximal bound with `ℓ = n₀` and `B₀ = 2`, crude bounds below `n₀`, and the
tail). -/
theorem exists_lintegral_fluxMajorant_le_normalized {d : ℕ} (hd : 2 ≤ d) :
    ∃ Cd C : ℝ, ∃ P : ℕ, 0 ≤ Cd ∧ 0 ≤ C ∧ ∀ M : ℝ, 2 ≤ M → ∀ R : ℝ, 0 ≤ R →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (c : Ω → Edge d → ℝ) (hc : ∀ ω e, 0 < c ω e), (∀ e, Measurable fun ω => c ω e) →
        IsFiniteRangeLaw d M R μ c → ∀ a b : ℕ → ℝ,
        (∀ n i j, ∫ ω, triadicA c hc n ω i j ∂μ = a n * (1 : Matrix (Fin d) (Fin d) ℝ) i j ∧
          ∫ ω, triadicB c hc n ω i j ∂μ = b n * (1 : Matrix (Fin d) (Fin d) ℝ) i j) →
        ∀ (n₀ n : ℕ), R < (3 : ℝ) ^ n₀ → n₀ ≤ n →
        (∀ k, n₀ ≤ k → 1 / 2 ≤ a k ∧ a k ≤ 2 ∧ 1 / 2 ≤ b k ∧ b k ≤ 2) →
        ∀ p : Fin d → ℝ, p ⬝ᵥ p = 1 →
        ∫⁻ ω, ENNReal.ofReal (fluxMajorant (c ω) (hc ω) n p ((b n)⁻¹ • p)) ∂μ ≤
          ENNReal.ofReal Cd * ((∑ k ∈ Finset.Icc n₀ n,
              ENNReal.ofReal ((3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - k)))) *
                (coarseDeviation μ c hc a b k + ENNReal.ofReal (a k - (b k)⁻¹ - (a n - (b n)⁻¹)))) +
              ENNReal.ofReal ((a n - (b n)⁻¹) ^ 2)) +
            ENNReal.ofReal (C * M ^ P * (3 : ℝ) ^ (-((1 / 4 : ℝ) * ((n : ℝ) - n₀)))) := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨Ct, hCt0, hCt⟩ := exists_lintegral_fluxTail_le_pow.{u_1} (d := d)
  obtain ⟨Cx, hCx0, hCx⟩ := exists_fluxScaleTerm_le_crude.{u_1} hd1
  obtain ⟨Cc, Pc, hCc0, hCc⟩ := exists_fluxScaleTerm_le_conc.{u_1} hd1
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (3 : ℝ) ^ (-(1 / 4 : ℝ)) := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have hr1 : r < 1 := by
    rw [hr]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = (1 - r)⁻¹ := ⟨_, rfl⟩
  have hG0 : 0 ≤ G := by rw [hG]; exact inv_nonneg.2 (by linarith)
  refine ⟨max (16 + 128 * d) (8 * G), (Cc + Cx) * G + Ct, Pc + 2,
    le_max_of_le_left (by positivity), by positivity, ?_⟩
  intro M hM R hR Ω _ μ _ c hc hcm hlaw a b hab n₀ n hRn hn₀n hmeans p hp
  have hM1 : 1 ≤ M := by linarith
  have hM0 : 0 < M := by linarith
  have hbn : 1 / 2 ≤ b n := (hmeans n hn₀n).2.2.1
  have hsumI := sum_flux_summand_le_target hn₀n
    (I := fluxScaleTerm μ c hc n p ((b n)⁻¹ • p))
    (V := fun k => coarseDeviation μ c hc a b k +
      ENNReal.ofReal (a k - (b k)⁻¹ - (a n - (b n)⁻¹)))
    (K := 16 + 128 * (d : ℝ)) (δ2 := (a n - (b n)⁻¹) ^ 2) (C₂ := Cc * M ^ Pc) (C₃ := Cx * M ^ 2)
    hr (by positivity) (by positivity) (by positivity) (by positivity)
    (hCc r hr M hM R μ c hc hcm hlaw a b hab n₀ n hRn hn₀n hmeans p hp)
    (hCx r hr M hM R μ c hc hcm hlaw a b hab n₀ n hn₀n hbn p hp)
  rw [← hG] at hsumI
  have htail := hCt r hr M hM R μ c hc hcm hlaw n n₀ p ((b n)⁻¹ • p) hp.le
    (inv_smul_dotProduct_self_le_four hbn hp)
  have hrpow : (3 : ℝ) ^ (-((1 / 4 : ℝ) * ((n : ℝ) - n₀))) = r ^ (n - n₀) := by
    rw [← Nat.cast_sub hn₀n, three_rpow_neg_quarter_mul_natCast_eq_pow, hr]
  rw [hrpow]
  exact (lintegral_fluxMajorant_le_sum_scales hc hcm n p ((b n)⁻¹ • p) (μ := μ)).trans
    ((add_le_add hsumI htail).trans (ofReal_flux_parts_le (by positivity) hG0 (by positivity)
      hCc0 hCx0 hCt0 hM1 (pow_nonneg hr0 _)))

end LatticeHC

end
