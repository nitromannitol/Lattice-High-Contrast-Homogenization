import LatticeHC.Support.WeakNorm.DivCurlCoarse
import LatticeHC.Support.WeakNorm.MajorantMeasurable

/-!
# The div–curl inequality in expectation

There are a depth `m₀` and constants `C, K` such that, for every stationary law with moment bound
and scalar means, `n ≥ m₀ + 2`, a unit vector `p` and `q = b_n^{-1}p`, `2^{-d}/4·δ_n − K((a_{n−m₀} −
a_n) + (b_{n−m₀} − b_n)/b_n²) ≤ C (E G')^{1/2} (E J')^{1/2}` with `G'`, `J'` the coarse majorants of
the gradient and flux scale sums: integrate the pointwise inequality against the mean of the linear
lower bound and apply Cauchy–Schwarz for lower integrals.
-/

open LatticeProb Matrix Finset MeasureTheory

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- **The Bochner integral is at most the lower integral of the positive part**: for an
integrable real function, `ofReal (∫ R) ≤ ∫⁻ ofReal R`. -/
theorem ofReal_integral_le_lintegral_ofReal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {R : Ω → ℝ} (hR : Integrable R μ) :
    ENNReal.ofReal (∫ ω, R ω ∂μ) ≤ ∫⁻ ω, ENNReal.ofReal (R ω) ∂μ := by
  have hle : ∫ ω, R ω ∂μ ≤ ∫ ω, max (R ω) 0 ∂μ :=
    integral_mono hR hR.pos_part fun ω => le_max_left _ _
  have heq := ofReal_integral_eq_lintegral_ofReal (μ := μ) (f := fun ω => max (R ω) 0) hR.pos_part
    (Filter.Eventually.of_forall fun ω => le_max_right _ _)
  refine (ENNReal.ofReal_le_ofReal hle).trans (heq.le.trans (le_of_eq ?_))
  refine lintegral_congr fun ω => ?_
  rw [ENNReal.ofReal_max, ENNReal.ofReal_zero]
  exact max_eq_left zero_le

/-- The square of `ofReal √x` is `ofReal x`, for every real `x`. -/
theorem ofReal_sqrt_rpow_two (x : ℝ) : ENNReal.ofReal (Real.sqrt x) ^ (2 : ℝ) =
    ENNReal.ofReal x := by
  rcases le_or_gt 0 x with hx | hx
  · rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, ← ENNReal.ofReal_pow
      (Real.sqrt_nonneg x), Real.sq_sqrt hx]
  · rw [Real.sqrt_eq_zero_of_nonpos hx.le, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos hx.le]
    simp

/-- **Cauchy–Schwarz for lower integrals of square roots**: for measurable `G, J`,
`∫⁻ ofReal √G · ofReal √J ≤ (∫⁻ ofReal G)^{1/2} (∫⁻ ofReal J)^{1/2}`. -/
theorem lintegral_ofReal_sqrt_mul_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {G J : Ω → ℝ} (hG : Measurable G) (hJ : Measurable J) :
    ∫⁻ ω, ENNReal.ofReal (Real.sqrt (G ω)) * ENNReal.ofReal (Real.sqrt (J ω)) ∂μ ≤
      (∫⁻ ω, ENNReal.ofReal (G ω) ∂μ) ^ (1 / 2 : ℝ) *
        (∫⁻ ω, ENNReal.ofReal (J ω) ∂μ) ^ (1 / 2 : ℝ) := by
  have hf : Measurable fun ω => ENNReal.ofReal (Real.sqrt (G ω)) :=
    ENNReal.measurable_ofReal.comp (Measurable.sqrt hG)
  have hg : Measurable fun ω => ENNReal.ofReal (Real.sqrt (J ω)) :=
    ENNReal.measurable_ofReal.comp (Measurable.sqrt hJ)
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    hf.aemeasurable hg.aemeasurable
  simp only [Pi.mul_apply, ofReal_sqrt_rpow_two] at h
  exact h

/-- **Integrating a pointwise Cauchy–Schwarz bound**: if `R ≤ C √G √J` pointwise, `R` is
integrable and `G, J` are measurable, then
`ofReal (∫ R) ≤ ofReal C (∫⁻ ofReal G)^{1/2} (∫⁻ ofReal J)^{1/2}`. -/
theorem ofReal_integral_le_mul_lintegral_rpow_half {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {R G J : Ω → ℝ} {C : ℝ} (hC : 0 ≤ C) (hR : Integrable R μ)
    (hG : Measurable G) (hJ : Measurable J)
    (h : ∀ ω, R ω ≤ C * Real.sqrt (G ω) * Real.sqrt (J ω)) :
    ENNReal.ofReal (∫ ω, R ω ∂μ) ≤ ENNReal.ofReal C *
      (∫⁻ ω, ENNReal.ofReal (G ω) ∂μ) ^ (1 / 2 : ℝ) *
        (∫⁻ ω, ENNReal.ofReal (J ω) ∂μ) ^ (1 / 2 : ℝ) := by
  have hf : Measurable fun ω => ENNReal.ofReal (Real.sqrt (G ω)) :=
    ENNReal.measurable_ofReal.comp (Measurable.sqrt hG)
  calc ENNReal.ofReal (∫ ω, R ω ∂μ) ≤ ∫⁻ ω, ENNReal.ofReal (R ω) ∂μ :=
        ofReal_integral_le_lintegral_ofReal hR
    _ ≤ ∫⁻ ω, ENNReal.ofReal C * (ENNReal.ofReal (Real.sqrt (G ω)) *
          ENNReal.ofReal (Real.sqrt (J ω))) ∂μ := by
        refine lintegral_mono fun ω => ?_
        rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← ENNReal.ofReal_mul hC, ← mul_assoc]
        exact ENNReal.ofReal_le_ofReal (h ω)
    _ = ENNReal.ofReal C * ∫⁻ ω, ENNReal.ofReal (Real.sqrt (G ω)) *
          ENNReal.ofReal (Real.sqrt (J ω)) ∂μ := by
        refine lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal C * ((∫⁻ ω, ENNReal.ofReal (G ω) ∂μ) ^ (1 / 2 : ℝ) *
          (∫⁻ ω, ENNReal.ofReal (J ω) ∂μ) ^ (1 / 2 : ℝ)) :=
        mul_le_mul_right (lintegral_ofReal_sqrt_mul_le hG hJ) _
    _ = _ := (mul_assoc _ _ _).symm

/-- **The div–curl inequality in expectation**: there are a depth `m₀` and constants `C, K` such
that for every stationary law with moment bound and scalar means, every `n ≥ m₀ + 2` and every unit
vector `p`, with `q = b_n^{-1} p`, `2^{-d}/4 · δ_n − K((a_{n−m₀} − a_n) + (b_{n−m₀} − b_n)/b_n²) ≤ C
(E G')^{1/2} (E J')^{1/2}`, `G'`, `J'` the coarse majorants of the gradient and flux scale sums:
integrate the pointwise inequality `exists_divCurl_coarse` against the mean bound
`integral_cutoffLowerLinear_ge`, and apply the Cauchy–Schwarz inequality for lower integrals. -/
theorem exists_divCurl_integrated :
    ∃ (m₀ : ℕ) (C K : ℝ), 0 ≤ C ∧ 0 ≤ K ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {M : ℝ}
        (c : Ω → Edge d → ℝ) (hc : ∀ ω e, 0 < c ω e), (∀ e, Measurable fun ω => c ω e) →
        IsEdgeShiftStationary (μ.map c) → MomentBound μ c M 1 → ∀ a b : ℕ → ℝ,
        (∀ n i j, ∫ ω, triadicA c hc n ω i j ∂μ = a n * (1 : Matrix (Fin d) (Fin d) ℝ) i j ∧
          ∫ ω, triadicB c hc n ω i j ∂μ = b n * (1 : Matrix (Fin d) (Fin d) ℝ) i j) →
        ∀ n : ℕ, m₀ + 2 ≤ n → ∀ p : Fin d → ℝ, p ⬝ᵥ p = 1 → 0 < b n →
        0 ≤ a n - (b n)⁻¹ → 0 ≤ a (n - m₀) - a n + (b (n - m₀) - b n) / b n ^ 2 →
        ENNReal.ofReal ((1 / 2 : ℝ) ^ d / 4 * (a n - (b n)⁻¹) -
            K * (a (n - m₀) - a n + (b (n - m₀) - b n) / b n ^ 2)) ≤
          ENNReal.ofReal C *
            (∫⁻ ω, ENNReal.ofReal (gradMajorant (c ω) (hc ω) n p ((b n)⁻¹ • p)) ∂μ) ^
              (1 / 2 : ℝ) *
            (∫⁻ ω, ENNReal.ofReal (fluxMajorant (c ω) (hc ω) n p ((b n)⁻¹ • p)) ∂μ) ^
              (1 / 2 : ℝ) := by
  obtain ⟨m₀, Cψ, C, hCψ, hC, hD1⟩ := exists_divCurl_coarse (d := d)
  refine ⟨m₀, C, (1 / 2 : ℝ) ^ d / 4 + 4 * 2 ^ d * Cψ ^ 2, hC, by positivity, ?_⟩
  intro Ω _ μ _ M c hc hcm hst hmom a b hab n hn p hp hb hD hΔ
  obtain ⟨ψc, -, hψavg, hψ⟩ := hD1 n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + m₀ := ⟨n - m₀, by omega⟩
  rw [Nat.add_sub_cancel] at hΔ hψ ⊢
  have hE := integral_cutoffLowerLinear_ge hc hcm hst hmom hab k m₀ p hp hb ψc
    ((1 / 2 : ℝ) ^ d / 4) Cψ le_rfl hψavg hD hΔ
  refine (ENNReal.ofReal_le_ofReal hE.2).trans ?_
  exact ofReal_integral_le_mul_lintegral_rpow_half hC hE.1
    (measurable_majorants hc hcm (k + m₀) p ((b (k + m₀))⁻¹ • p)).1
    (measurable_majorants hc hcm (k + m₀) p ((b (k + m₀))⁻¹ • p)).2
    fun ω => hψ (c ω) (hc ω) p ((b (k + m₀))⁻¹ • p)

end LatticeHC

end
