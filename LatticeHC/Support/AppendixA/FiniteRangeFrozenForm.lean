import LatticeHC.Model

/-!
# The frozen form of the finite-range rate

The provider of `p:finite-range` bounds the means by pairs of inequalities and states `r_R` with the
integer ceiling and a constant `C₀`; the frozen statement uses `Set.Icc` and the natural ceiling
with an existential constant. Taking `C(d) = max |C₀| 1` makes `r_R` a natural number at least the
provider's, and enlarging the constant transfers the decay.
-/

universe u

open MeasureTheory ProbabilityTheory LatticeProb Matrix
open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- The logarithm in the decay threshold of the frozen statement is nonnegative. -/
theorem logb_three_max_abs_one_mul_nonneg {C₀ R : ℝ} (hR : 0 ≤ R) :
    0 ≤ Real.logb 3 (max |C₀| 1 * (R + 1)) := by
  apply Real.logb_nonneg (by norm_num)
  have h1 : (1 : ℝ) ≤ max |C₀| 1 := le_max_right _ _
  nlinarith

/-- Replacing `C₀` by `max |C₀| 1` can only raise the integer ceiling of the logarithm. -/
theorem ceil_logb_three_le_ceil_logb_three_max_abs_one {C₀ R : ℝ} (hR : 0 ≤ R) :
    ⌈Real.logb 3 (C₀ * (R + 1))⌉ ≤ ⌈Real.logb 3 (max |C₀| 1 * (R + 1))⌉ := by
  apply Int.ceil_le_ceil
  have hR1 : 0 < R + 1 := by linarith
  rw [← Real.logb_abs 3 (C₀ * (R + 1)), abs_mul, abs_of_pos hR1]
  by_cases h0 : C₀ = 0
  · subst h0
    simpa using logb_three_max_abs_one_mul_nonneg (C₀ := 0) hR
  · exact Real.logb_le_logb_of_le (by norm_num) (mul_pos (abs_pos.mpr h0) hR1)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hR1.le)

/-- **`p:finite-range` in the form of its frozen statement**, from the conclusion of its provider
(which bounds the means by `≤` pairs and states `r_R` with the integer ceiling): take
`C(d) = max |C₀| 1`, so that `r_R` is a natural number at least the provider's, and enlarge the
constant. -/
theorem finite_range_rate_of_provider {d : ℕ} (_hd : 2 ≤ d)
    (hprov :
        ∃ κ C₀ : ℝ, 0 < κ ∧ κ < 1 ∧ ∀ M : ℝ, 2 ≤ M → ∃ C : ℝ, ∀ R : ℝ, 0 ≤ R →
          ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
            (c : Ω → Edge d → ℝ) (hc : ∀ ω e, 0 < c ω e), (∀ e, Measurable fun ω => c ω e) →
            IsFiniteRangeLaw d M R μ c →
          ∃ a b : ℕ → ℝ, (∀ n, M⁻¹ ≤ a n ∧ a n ≤ M ∧ M⁻¹ ≤ b n ∧ b n ≤ M ∧
              (∀ i j, ∫ ω, triadicA c hc n ω i j ∂μ = a n * (1 : Matrix (Fin d) (Fin d) ℝ) i j) ∧
              (∀ i j, ∫ ω, triadicB c hc n ω i j ∂μ = b n * (1 : Matrix (Fin d) (Fin d) ℝ) i j) ∧
              0 ≤ a n - (b n)⁻¹ ∧ a n - (b n)⁻¹ ≤ M) ∧ Antitone a ∧ Antitone b ∧
            ∀ n : ℕ, ⌈Real.logb 3 (C₀ * (R + 1))⌉ ≤ (n : ℤ) →
              a n - (b n)⁻¹ ≤ C * (3 : ℝ) ^ (-(κ * ((n : ℝ) - ⌈Real.logb 3 (C₀ * (R + 1))⌉)))) :
    ∃ κ C₁ : ℝ, 0 < κ ∧ κ < 1 ∧ ∀ M : ℝ, 2 ≤ M → ∃ C₂ : ℝ, ∀ R : ℝ, 0 ≤ R →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (c : Ω → Edge d → ℝ) (hc : ∀ ω e, 0 < c ω e), (∀ e, Measurable fun ω => c ω e) →
        IsFiniteRangeLaw d M R μ c →
      ∃ a b : ℕ → ℝ, (∀ n, a n ∈ Set.Icc M⁻¹ M ∧ b n ∈ Set.Icc M⁻¹ M ∧
          (∀ i j, ∫ ω, triadicA c hc n ω i j ∂μ = a n * (1 : Matrix (Fin d) (Fin d) ℝ) i j) ∧
          (∀ i j, ∫ ω, triadicB c hc n ω i j ∂μ = b n * (1 : Matrix (Fin d) (Fin d) ℝ) i j) ∧
          0 ≤ a n - (b n)⁻¹ ∧ a n - (b n)⁻¹ ≤ M) ∧ Antitone a ∧ Antitone b ∧
        ∀ n : ℕ, ⌈Real.logb 3 (C₁ * (R + 1))⌉₊ ≤ n →
          a n - (b n)⁻¹ ≤
            C₂ * (3 : ℝ) ^ (-(κ * ((n : ℝ) - ⌈Real.logb 3 (C₁ * (R + 1))⌉₊))) := by
  obtain ⟨κ, C₀, hκ, hκ1, h⟩ := hprov
  refine ⟨κ, max |C₀| 1, hκ, hκ1, fun M hM => ?_⟩
  obtain ⟨C, hC⟩ := h M hM
  refine ⟨max C 0, ?_⟩
  intro R hR Ω _ μ _ c hc hmeas hlaw
  obtain ⟨a, b, hab, ha, hb, hdec⟩ := hC R hR μ c hc hmeas hlaw
  refine ⟨a, b, fun n => ?_, ha, hb, fun n hn => ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hab n
    exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6, h7, h8⟩
  · have hN : ((⌈Real.logb 3 (max |C₀| 1 * (R + 1))⌉₊ : ℕ) : ℤ) =
        ⌈Real.logb 3 (max |C₀| 1 * (R + 1))⌉ :=
      Int.natCast_ceil_eq_ceil (logb_three_max_abs_one_mul_nonneg hR)
    have hle : ⌈Real.logb 3 (C₀ * (R + 1))⌉ ≤
        ⌈Real.logb 3 (max |C₀| 1 * (R + 1))⌉ :=
      ceil_logb_three_le_ceil_logb_three_max_abs_one hR
    have hnZ : ⌈Real.logb 3 (C₀ * (R + 1))⌉ ≤ (n : ℤ) := by
      have : ((⌈Real.logb 3 (max |C₀| 1 * (R + 1))⌉₊ : ℕ) : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
      omega
    have hcast : ((⌈Real.logb 3 (max |C₀| 1 * (R + 1))⌉₊ : ℕ) : ℝ) =
        ((⌈Real.logb 3 (max |C₀| 1 * (R + 1))⌉ : ℤ) : ℝ) := by
      rw [← hN]; norm_cast
    have hleR : ((⌈Real.logb 3 (C₀ * (R + 1))⌉ : ℤ) : ℝ) ≤
        ((⌈Real.logb 3 (max |C₀| 1 * (R + 1))⌉ : ℤ) : ℝ) := by exact_mod_cast hle
    have hpow : (3 : ℝ) ^ (-(κ * ((n : ℝ) - ⌈Real.logb 3 (C₀ * (R + 1))⌉))) ≤
        (3 : ℝ) ^ (-(κ * ((n : ℝ) - ⌈Real.logb 3 (max |C₀| 1 * (R + 1))⌉₊))) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      rw [hcast]
      nlinarith
    calc a n - (b n)⁻¹
        ≤ C * (3 : ℝ) ^ (-(κ * ((n : ℝ) - ⌈Real.logb 3 (C₀ * (R + 1))⌉))) := hdec n hnZ
      _ ≤ max C 0 * (3 : ℝ) ^ (-(κ * ((n : ℝ) - ⌈Real.logb 3 (C₀ * (R + 1))⌉))) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (le_max_right _ _)

end LatticeHC

end
