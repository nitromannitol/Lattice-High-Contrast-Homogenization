import LatticeHC.Support.AppendixA.DeviationBound
import LatticeHC.Support.AppendixA.VarianceFluct
import LatticeHC.Support.AppendixA.VarianceGap
import LatticeHC.Support.WeakNorm.Maximal

/-!
# The coarse deviation above a concentration scale

For `k ≥ ℓ` and a law of range `R < 3^ℓ` with scalar means bounded by `B₀` at the scales `ℓ` and
`k`, `v_k ≤ C_d B₀² + C 3^{−d(k−ℓ)}`: `‖X_{□_k}‖ ≤ d tr X_{□_k} ≤ d(dβ + d‖S_{k,ℓ} − β Id‖)` by the
trace sandwich, and the child average concentrates.
-/

open LatticeProb Matrix Finset MeasureTheory
open scoped Matrix.Norms.L2Operator ENNReal NNReal

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- A coarse-grained matrix (symmetric, with nonnegative quadratic form) whose trace is at most
`dα + dT` lies within `d² B₀ + d² T + B₀` of any scalar matrix `a • 1` with `|α|, |a| ≤ B₀`:
`‖Z‖ ≤ d tr Z`. -/
theorem norm_sub_smul_one_le_of_trace {Z : Matrix (Fin d) (Fin d) ℝ} {α a B₀ T : ℝ}
    (hZ : Z.IsSymm) (h0 : ∀ p : Fin d → ℝ, 0 ≤ p ⬝ᵥ (Z *ᵥ p))
    (htr : Z.trace ≤ d * α + d * T) (hα : |α| ≤ B₀) (ha : |a| ≤ B₀) :
    ‖Z - a • (1 : Matrix (Fin d) (Fin d) ℝ)‖ ≤ (d : ℝ) ^ 2 * B₀ + (d : ℝ) ^ 2 * T + B₀ := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h1 : ‖Z‖ ≤ d * Z.trace := opNorm_le_card_mul_trace_of_form_nonneg hZ h0
  have h2 : α ≤ B₀ := (le_abs_self α).trans hα
  have h3 : ‖a • (1 : Matrix (Fin d) (Fin d) ℝ)‖ ≤ B₀ := (norm_smul_one_le_abs a).trans ha
  have h4 : ‖Z‖ ≤ (d : ℝ) ^ 2 * B₀ + (d : ℝ) ^ 2 * T := by
    calc ‖Z‖ ≤ d * Z.trace := h1
      _ ≤ d * (d * α + d * T) := mul_le_mul_of_nonneg_left htr hd
      _ ≤ d * (d * B₀ + d * T) := by gcongr
      _ = (d : ℝ) ^ 2 * B₀ + (d : ℝ) ^ 2 * T := by ring
  calc ‖Z - a • (1 : Matrix (Fin d) (Fin d) ℝ)‖
      ≤ ‖Z‖ + ‖a • (1 : Matrix (Fin d) (Fin d) ℝ)‖ := norm_sub_le _ _
    _ ≤ (d : ℝ) ^ 2 * B₀ + (d : ℝ) ^ 2 * T + B₀ := by linarith

/-- **Pointwise bound of the deviation by the centred child averages**: for coarse-grained
matrices `A, B` (symmetric, nonnegative forms) whose traces are at most `dα + d T_A` and
`dβ + d T_B`, with all four scalars bounded by `B₀`,
`max(‖A − a‖, ‖B − b‖)² ≤ 2 (d² + 1)² B₀² + 2 d⁴ (T_A² + T_B²)`. -/
theorem sq_max_norm_sub_smul_one_le_of_trace {A B : Matrix (Fin d) (Fin d) ℝ}
    {α β a b B₀ TA TB : ℝ} (hAs : A.IsSymm) (hA0 : ∀ p : Fin d → ℝ, 0 ≤ p ⬝ᵥ (A *ᵥ p))
    (hBs : B.IsSymm) (hB0 : ∀ p : Fin d → ℝ, 0 ≤ p ⬝ᵥ (B *ᵥ p))
    (hAtr : A.trace ≤ d * α + d * TA) (hBtr : B.trace ≤ d * β + d * TB) (hTA : 0 ≤ TA)
    (hTB : 0 ≤ TB) (hα : |α| ≤ B₀) (hβ : |β| ≤ B₀) (ha : |a| ≤ B₀) (hb : |b| ≤ B₀) :
    max ‖A - a • (1 : Matrix (Fin d) (Fin d) ℝ)‖ ‖B - b • (1 : Matrix (Fin d) (Fin d) ℝ)‖ ^ 2 ≤
      2 * ((d : ℝ) ^ 2 + 1) ^ 2 * B₀ ^ 2 + 2 * (d : ℝ) ^ 4 * (TA ^ 2 + TB ^ 2) := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hB₀ : 0 ≤ B₀ := (abs_nonneg _).trans ha
  have hx := norm_sub_smul_one_le_of_trace hAs hA0 hAtr hα ha
  have hy := norm_sub_smul_one_le_of_trace hBs hB0 hBtr hβ hb
  have hsq : ∀ x t : ℝ, 0 ≤ x → 0 ≤ t → x ≤ (d : ℝ) ^ 2 * B₀ + (d : ℝ) ^ 2 * t + B₀ →
      x ^ 2 ≤ 2 * ((d : ℝ) ^ 2 + 1) ^ 2 * B₀ ^ 2 + 2 * (d : ℝ) ^ 4 * t ^ 2 :=
    fun x t hx0 ht hxt => by
      have h := pow_le_pow_left₀ hx0 hxt 2
      nlinarith [sq_nonneg (((d : ℝ) ^ 2 + 1) * B₀ - (d : ℝ) ^ 2 * t)]
  have e1 := hsq _ _ (norm_nonneg _) hTA hx
  have e2 := hsq _ _ (norm_nonneg _) hTB hy
  have hTA2 := sq_nonneg TA
  have hTB2 := sq_nonneg TB
  have hd4 : (0 : ℝ) ≤ 2 * (d : ℝ) ^ 4 := by positivity
  rcases max_choice ‖A - a • (1 : Matrix (Fin d) (Fin d) ℝ)‖
      ‖B - b • (1 : Matrix (Fin d) (Fin d) ℝ)‖ with h | h <;> rw [h]
  · nlinarith [mul_nonneg hd4 hTB2]
  · nlinarith [mul_nonneg hd4 hTA2]

/-- **From a moment of order `2m` to the second moment** on a probability space (Jensen): if
`E f^{2m} ≤ K` then `E f² ≤ K^{1/m}`. -/
theorem lintegral_sq_le_of_lintegral_pow_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f) (hf0 : ∀ ω, 0 ≤ f ω) {m : ℕ}
    (hm : 0 < m) {K : ℝ} (hK : 0 ≤ K)
    (h : ∫⁻ ω, ENNReal.ofReal (f ω) ^ (2 * m) ∂μ ≤ ENNReal.ofReal K) :
    ∫⁻ ω, ENNReal.ofReal (f ω) ^ 2 ∂μ ≤ ENNReal.ofReal (K ^ (1 / (m : ℝ))) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hm1 : (1 : ℝ) ≤ m := (Nat.one_le_cast (α := ℝ)).2 hm
  have hJ := lintegral_ofReal_rpow_le_rpow_lintegral_ofReal_rpow (μ := μ) hf hf0 (a := 2)
    (b := ((2 * m : ℕ) : ℝ)) (by norm_num) (by push_cast; linarith)
  simp only [ENNReal.rpow_natCast, ENNReal.rpow_two] at hJ
  have hexp : (2 : ℝ) / ((2 * m : ℕ) : ℝ) = 1 / (m : ℝ) := by
    push_cast
    field_simp
  rw [hexp] at hJ
  rw [← ENNReal.ofReal_rpow_of_nonneg hK (by positivity)]
  exact hJ.trans (ENNReal.rpow_le_rpow h (by positivity))

/-- The `m`-th root of the concentration constant: `(CK (x⁻¹)^m)^{1/m} = CK^{1/m} x⁻¹`. -/
theorem mul_inv_pow_rpow_one_div_eq {CK x : ℝ} (hCK : 0 ≤ CK) (hx : 0 < x) {m : ℕ}
    (hm : 0 < m) :
    (CK * (x⁻¹) ^ m) ^ (1 / (m : ℝ)) = CK ^ (1 / (m : ℝ)) * x⁻¹ := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  rw [Real.mul_rpow hCK (pow_nonneg (inv_nonneg.2 hx.le) _), ← Real.rpow_natCast,
    ← Real.rpow_mul (inv_nonneg.2 hx.le), mul_one_div_cancel hm', Real.rpow_one]

/-- A power of `3` with a natural exponent is the reciprocal of the matching negative real power. -/
theorem inv_three_pow_eq_rpow_neg (d e : ℕ) :
    (((3 : ℝ) ^ (d * e))⁻¹) = (3 : ℝ) ^ (-((d : ℝ) * (e : ℝ))) := by
  rw [Real.rpow_neg (by norm_num), ← Nat.cast_mul, Real.rpow_natCast]

end LatticeHC

end
