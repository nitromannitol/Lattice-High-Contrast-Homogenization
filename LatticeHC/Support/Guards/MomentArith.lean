import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Extended-nonnegative arithmetic for the two-point moment bound

For a conductance `c` taking the two values `2` and `1/2` with equal probability, the moment
`(E[c^P + c^{-P}])^{1/P}` is at most `4` for every exponent `P ≥ 1`. This file records the
elementary `ℝ≥0∞` arithmetic behind that bound; it involves no measure theory.

The two facts are:

* `2 ^ P + 2 ^ (-P) ≤ 4 ^ P` for `1 ≤ P`, and
* the averaged bracket `2⁻¹ * ((2 ^ P + 2 ^ (-P)) + ((2⁻¹) ^ P + (2⁻¹) ^ (-P)))` equals
  `2 ^ P + 2 ^ (-P)`, so its `1 / P`-th power is at most `4`.

All powers are `ENNReal.rpow` (real exponent).
-/

namespace LatticeHC

open scoped ENNReal

/-- For `P ≥ 1`, `2 ^ P + 2 ^ (-P) ≤ 4 ^ P` in `ℝ≥0∞`. -/
theorem two_rpow_add_two_rpow_neg_le {P : ℝ} (hP : 1 ≤ P) :
    (2 : ℝ≥0∞) ^ P + (2 : ℝ≥0∞) ^ (-P) ≤ (4 : ℝ≥0∞) ^ P := by
  have hP0 : 0 < P := lt_of_lt_of_le one_pos hP
  have h2one : (1 : ℝ≥0∞) ≤ 2 := one_le_two
  have hneg : (2 : ℝ≥0∞) ^ (-P) ≤ 1 :=
    ENNReal.rpow_le_one_of_one_le_of_neg h2one (neg_neg_of_pos hP0)
  have hpos : (1 : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ P := ENNReal.one_le_rpow h2one hP0
  have hsum : (2 : ℝ≥0∞) ^ P + (2 : ℝ≥0∞) ^ (-P) ≤ (2 : ℝ≥0∞) ^ (1 + P) := by
    calc (2 : ℝ≥0∞) ^ P + (2 : ℝ≥0∞) ^ (-P) ≤ (2 : ℝ≥0∞) ^ P + (2 : ℝ≥0∞) ^ P :=
          add_le_add le_rfl (hneg.trans hpos)
      _ = (2 : ℝ≥0∞) ^ (1 + P) := by
          rw [ENNReal.rpow_add 1 P two_ne_zero ENNReal.ofNat_ne_top, ENNReal.rpow_one, two_mul]
  have hexp : (2 : ℝ≥0∞) ^ (1 + P) ≤ (2 : ℝ≥0∞) ^ (2 * P) :=
    ENNReal.rpow_le_rpow_of_exponent_le h2one (by linarith)
  have hfour : (2 : ℝ≥0∞) ^ (2 * P) = (4 : ℝ≥0∞) ^ P := by
    have h22 : (2 : ℝ≥0∞) ^ (2 : ℝ) = 4 := by
      rw [ENNReal.rpow_two]
      norm_num
    rw [ENNReal.rpow_mul, h22]
  exact hsum.trans (hexp.trans hfour.le)

/-- The averaged bracket over the two-point law `{2, 1/2}` has `1 / P`-th power at most `4`. -/
theorem twoPoint_moment_arith {P : ℝ} (hP : 1 ≤ P) :
    ((2 : ℝ≥0∞)⁻¹ * (((2 : ℝ≥0∞) ^ P + (2 : ℝ≥0∞) ^ (-P)) +
        (((2 : ℝ≥0∞)⁻¹) ^ P + ((2 : ℝ≥0∞)⁻¹) ^ (-P)))) ^ (1 / P) ≤ (4 : ℝ≥0∞) := by
  have hP0 : 0 < P := lt_of_lt_of_le one_pos hP
  have hbracket : (2 : ℝ≥0∞)⁻¹ * (((2 : ℝ≥0∞) ^ P + (2 : ℝ≥0∞) ^ (-P)) +
      (((2 : ℝ≥0∞)⁻¹) ^ P + ((2 : ℝ≥0∞)⁻¹) ^ (-P))) = (2 : ℝ≥0∞) ^ P + (2 : ℝ≥0∞) ^ (-P) := by
    have h1 : ((2 : ℝ≥0∞)⁻¹) ^ P = (2 : ℝ≥0∞) ^ (-P) := by
      rw [ENNReal.inv_rpow, ENNReal.rpow_neg]
    have h2 : ((2 : ℝ≥0∞)⁻¹) ^ (-P) = (2 : ℝ≥0∞) ^ P := by
      rw [ENNReal.inv_rpow, ENNReal.rpow_neg, inv_inv]
    rw [h1, h2, add_comm ((2 : ℝ≥0∞) ^ (-P)) ((2 : ℝ≥0∞) ^ P), ← two_mul,
      ENNReal.inv_mul_cancel_left two_ne_zero ENNReal.ofNat_ne_top]
  rw [hbracket]
  calc ((2 : ℝ≥0∞) ^ P + (2 : ℝ≥0∞) ^ (-P)) ^ (1 / P) ≤ ((4 : ℝ≥0∞) ^ P) ^ (1 / P) :=
        ENNReal.rpow_le_rpow (two_rpow_add_two_rpow_neg_le hP) (one_div_nonneg.2 hP0.le)
    _ = (4 : ℝ≥0∞) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hP0.ne', ENNReal.rpow_one]

/-- The `ENNReal.ofReal` form of `twoPoint_moment_arith`. -/
theorem twoPoint_moment_arith_ofReal {P : ℝ} (hP : 1 ≤ P) :
    ((2 : ℝ≥0∞)⁻¹ * ((ENNReal.ofReal 2 ^ P + ENNReal.ofReal 2 ^ (-P)) +
        (ENNReal.ofReal ((2 : ℝ)⁻¹) ^ P + ENNReal.ofReal ((2 : ℝ)⁻¹) ^ (-P)))) ^ (1 / P) ≤
      ENNReal.ofReal 4 := by
  rw [ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat,
    ENNReal.ofReal_ofNat]
  exact twoPoint_moment_arith hP

/-- The averaged bracket over the two-point law `{2, 1/2}` is at most `4 ^ P`. -/
theorem twoPoint_moment_le_four {P : ℝ} (hP : 1 ≤ P) :
    (2 : ℝ≥0∞)⁻¹ * (((2 : ℝ≥0∞) ^ P + (2 : ℝ≥0∞) ^ (-P)) +
        (((2 : ℝ≥0∞)⁻¹) ^ P + ((2 : ℝ≥0∞)⁻¹) ^ (-P))) ≤ (4 : ℝ≥0∞) ^ P := by
  have hP0 : 0 < P := lt_of_lt_of_le one_pos hP
  have hbracket : (2 : ℝ≥0∞)⁻¹ * (((2 : ℝ≥0∞) ^ P + (2 : ℝ≥0∞) ^ (-P)) +
      (((2 : ℝ≥0∞)⁻¹) ^ P + ((2 : ℝ≥0∞)⁻¹) ^ (-P))) = (2 : ℝ≥0∞) ^ P + (2 : ℝ≥0∞) ^ (-P) := by
    have h1 : ((2 : ℝ≥0∞)⁻¹) ^ P = (2 : ℝ≥0∞) ^ (-P) := by
      rw [ENNReal.inv_rpow, ENNReal.rpow_neg]
    have h2 : ((2 : ℝ≥0∞)⁻¹) ^ (-P) = (2 : ℝ≥0∞) ^ P := by
      rw [ENNReal.inv_rpow, ENNReal.rpow_neg, inv_inv]
    rw [h1, h2, add_comm ((2 : ℝ≥0∞) ^ (-P)) ((2 : ℝ≥0∞) ^ P), ← two_mul,
      ENNReal.inv_mul_cancel_left two_ne_zero ENNReal.ofNat_ne_top]
  rw [hbracket]
  exact two_rpow_add_two_rpow_neg_le hP

/-- For `P ≥ 2`, `2 * 4 ^ P + 1 ≤ 8 ^ P` in `ℝ≥0∞`. -/
theorem two_mul_four_rpow_add_one_le_eight_rpow {P : ℝ} (hP : 2 ≤ P) :
    2 * (4 : ℝ≥0∞) ^ P + 1 ≤ (8 : ℝ≥0∞) ^ P := by
  have h8 : (8 : ℝ≥0∞) ^ P = (2 : ℝ≥0∞) ^ P * (4 : ℝ≥0∞) ^ P := by
    rw [show (8 : ℝ≥0∞) = 2 * 4 by norm_num,
      ENNReal.mul_rpow_of_nonneg _ _ (by linarith : (0 : ℝ) ≤ P)]
  have h4P : (2 : ℝ≥0∞) ^ P ≥ 4 := by
    calc (4 : ℝ≥0∞) = (2 : ℝ≥0∞) ^ (2 : ℝ) := by rw [ENNReal.rpow_two]; norm_num
      _ ≤ (2 : ℝ≥0∞) ^ P := ENNReal.rpow_le_rpow_of_exponent_le one_le_two hP
  have h4P1 : (1 : ℝ≥0∞) ≤ (4 : ℝ≥0∞) ^ P := ENNReal.one_le_rpow (by norm_num) (by linarith)
  have h1 : (1 : ℝ≥0∞) ≤ 2 * (4 : ℝ≥0∞) ^ P := by
    calc (1 : ℝ≥0∞) = 1 * 1 := (mul_one 1).symm
      _ ≤ 2 * (4 : ℝ≥0∞) ^ P := mul_le_mul (by norm_num) h4P1
          (show (0 : ℝ≥0∞) ≤ 1 by simp) (show (0 : ℝ≥0∞) ≤ 2 by simp)
  calc 2 * (4 : ℝ≥0∞) ^ P + 1 ≤ 2 * (4 : ℝ≥0∞) ^ P + 2 * (4 : ℝ≥0∞) ^ P := by
        simpa [add_comm] using add_le_add_right h1 (2 * (4 : ℝ≥0∞) ^ P)
    _ = 4 * (4 : ℝ≥0∞) ^ P := by ring
    _ ≤ (2 : ℝ≥0∞) ^ P * (4 : ℝ≥0∞) ^ P := by gcongr
    _ = (8 : ℝ≥0∞) ^ P := h8.symm

end LatticeHC
