import LatticeHC.Model.Hypotheses

/-!
# First moments under (H1)

The moment bound of (H1), `E[c_e^P + c_e^{-P} + …] ≤ M^P` with `P = 64(d+1) ≥ 1`, gives
`E c_e ≤ M` and `E c_e⁻¹ ≤ M` by Jensen's inequality, since `x ↦ x^P` is convex
on `[0, ∞]`. In particular `c_e` and `c_e⁻¹` are integrable, as the effective conductivity
requires.
-/

namespace LatticeHC

open MeasureTheory LatticeProb

variable {d : ℕ}

/-- From a finite moment of order `P ≥ 1` of a nonnegative measurable function `g`, deduce
that `g` is integrable and that its first moment is bounded by `M`. -/
lemma integrable_and_integral_le_of_moment {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {g : Ω → ℝ} {P M : ℝ} (hP : 1 ≤ P)
    (hM : 0 ≤ M)
    (hg : 0 ≤ᵐ[μ] g) (hgm : AEStronglyMeasurable g μ)
    (hmom : ∫⁻ ω, ENNReal.ofReal (g ω) ^ P ∂μ ≤ ENNReal.ofReal M ^ P) :
    Integrable g μ ∧ ∫ ω, g ω ∂μ ≤ M := by
  have hP0 : (0 : ℝ) < P := lt_of_lt_of_le zero_lt_one hP
  have hPne : P ≠ 0 := hP0.ne'
  have h1P : 0 ≤ 1 / P := by positivity
  have hLp1 : eLpNorm g 1 μ = ∫⁻ ω, ENNReal.ofReal (g ω) ∂μ := by
    rw [eLpNorm_one_eq_lintegral_enorm]
    refine lintegral_congr_ae ?_
    filter_upwards [hg] with ω hω
    rw [Real.enorm_eq_ofReal hω]
  have hLpP : eLpNorm g (ENNReal.ofReal P) μ =
      (∫⁻ ω, ENNReal.ofReal (g ω) ^ P ∂μ) ^ (1 / P) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hP0).ne'
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hP0.le]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [hg] with ω hω
    rw [Real.enorm_eq_ofReal hω]
  have hbound : eLpNorm g (ENNReal.ofReal P) μ ≤ ENNReal.ofReal M := by
    rw [hLpP]
    calc (∫⁻ ω, ENNReal.ofReal (g ω) ^ P ∂μ) ^ (1 / P)
        ≤ (ENNReal.ofReal M ^ P) ^ (1 / P) := ENNReal.rpow_le_rpow hmom h1P
      _ = ENNReal.ofReal M := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hPne, ENNReal.rpow_one]
  have hLp : ∫⁻ ω, ENNReal.ofReal (g ω) ∂μ ≤ ENNReal.ofReal M := by
    calc ∫⁻ ω, ENNReal.ofReal (g ω) ∂μ = eLpNorm g 1 μ := hLp1.symm
      _ ≤ eLpNorm g (ENNReal.ofReal P) μ :=
          eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.one_le_ofReal.mpr hP) hgm
      _ ≤ ENNReal.ofReal M := hbound
  refine ⟨⟨hgm, (hasFiniteIntegral_iff_ofReal hg).2 ?_⟩, ?_⟩
  · exact lt_of_le_of_lt hLp ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae hg hgm]
    exact ENNReal.toReal_le_of_le_ofReal hM hLp

/-- Under (H1), `E c_e ≤ M` and `E c_e⁻¹ ≤ M`, and `c_e`, `c_e⁻¹` are integrable. -/
theorem integrable_of_hypH1 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M : ℝ} (hM : 0 ≤ M) {c : Ω → Edge d → ℝ} {m : Ω → Site d → ℝ}
    {cR : ℕ → Ω → Edge d → ℝ} (hcm : ∀ e, Measurable fun ω => c ω e)
    (hpos : ∀ ω e, 0 < c ω e) (hH1 : HypH1 d M μ c m cR) (e : Edge d) :
    Integrable (fun ω => c ω e) μ ∧ Integrable (fun ω => (c ω e)⁻¹) μ ∧
      ∫ ω, c ω e ∂μ ≤ M ∧ ∫ ω, (c ω e)⁻¹ ∂μ ≤ M := by
  have hP1 : (1 : ℝ) ≤ momentExp d := one_le_momentExp d
  obtain ⟨-, -, -, hMoment⟩ := hH1
  have hmom := hMoment e 0 2 (by norm_num)
  have hA : ∫⁻ ω, ENNReal.ofReal (c ω e) ^ momentExp d ∂μ ≤
      ENNReal.ofReal M ^ momentExp d := by
    refine (lintegral_mono ?_).trans hmom
    intro ω
    calc ENNReal.ofReal (c ω e) ^ momentExp d
        ≤ ENNReal.ofReal (c ω e) ^ momentExp d +
            ENNReal.ofReal (c ω e) ^ (-momentExp d) := le_self_add
      _ ≤ ENNReal.ofReal (c ω e) ^ momentExp d +
            ENNReal.ofReal (c ω e) ^ (-momentExp d) +
            ENNReal.ofReal (cR 2 ω e) ^ momentExp d := le_self_add
      _ ≤ ENNReal.ofReal (c ω e) ^ momentExp d +
            ENNReal.ofReal (c ω e) ^ (-momentExp d) +
            ENNReal.ofReal (cR 2 ω e) ^ momentExp d +
            ENNReal.ofReal (cR 2 ω e) ^ (-momentExp d) := le_self_add
      _ ≤ ENNReal.ofReal (c ω e) ^ momentExp d +
            ENNReal.ofReal (c ω e) ^ (-momentExp d) +
            ENNReal.ofReal (cR 2 ω e) ^ momentExp d +
            ENNReal.ofReal (cR 2 ω e) ^ (-momentExp d) +
            ENNReal.ofReal (m ω 0) ^ momentExp d := le_self_add
  have hB : ∫⁻ ω, ENNReal.ofReal (c ω e) ^ (-momentExp d) ∂μ ≤
      ENNReal.ofReal M ^ momentExp d := by
    refine (lintegral_mono ?_).trans hmom
    intro ω
    calc ENNReal.ofReal (c ω e) ^ (-momentExp d)
        ≤ ENNReal.ofReal (c ω e) ^ momentExp d +
            ENNReal.ofReal (c ω e) ^ (-momentExp d) := le_add_self
      _ ≤ ENNReal.ofReal (c ω e) ^ momentExp d +
            ENNReal.ofReal (c ω e) ^ (-momentExp d) +
            ENNReal.ofReal (cR 2 ω e) ^ momentExp d := le_self_add
      _ ≤ ENNReal.ofReal (c ω e) ^ momentExp d +
            ENNReal.ofReal (c ω e) ^ (-momentExp d) +
            ENNReal.ofReal (cR 2 ω e) ^ momentExp d +
            ENNReal.ofReal (cR 2 ω e) ^ (-momentExp d) := le_self_add
      _ ≤ ENNReal.ofReal (c ω e) ^ momentExp d +
            ENNReal.ofReal (c ω e) ^ (-momentExp d) +
            ENNReal.ofReal (cR 2 ω e) ^ momentExp d +
            ENNReal.ofReal (cR 2 ω e) ^ (-momentExp d) +
            ENNReal.ofReal (m ω 0) ^ momentExp d := le_self_add
  have hB' : ∫⁻ ω, ENNReal.ofReal ((c ω e)⁻¹) ^ momentExp d ∂μ ≤
      ENNReal.ofReal M ^ momentExp d := by
    calc ∫⁻ ω, ENNReal.ofReal ((c ω e)⁻¹) ^ momentExp d ∂μ
        = ∫⁻ ω, ENNReal.ofReal (c ω e) ^ (-momentExp d) ∂μ := by
          refine lintegral_congr fun ω => ?_
          rw [ENNReal.rpow_neg, ← ENNReal.inv_rpow, ← ENNReal.ofReal_inv_of_pos (hpos ω e)]
      _ ≤ ENNReal.ofReal M ^ momentExp d := hB
  have hc0 : 0 ≤ᵐ[μ] fun ω => c ω e :=
    Filter.Eventually.of_forall fun ω => (hpos ω e).le
  have hc0' : 0 ≤ᵐ[μ] fun ω => (c ω e)⁻¹ :=
    Filter.Eventually.of_forall fun ω => inv_nonneg.mpr (hpos ω e).le
  obtain ⟨hint1, hle1⟩ := integrable_and_integral_le_of_moment (g := fun ω => c ω e) hP1 hM
    hc0 (hcm e).aestronglyMeasurable hA
  obtain ⟨hint2, hle2⟩ := integrable_and_integral_le_of_moment (g := fun ω => (c ω e)⁻¹)
    hP1 hM hc0' (hcm e).inv.aestronglyMeasurable hB'
  exact ⟨hint1, hint2, hle1, hle2⟩

end LatticeHC
