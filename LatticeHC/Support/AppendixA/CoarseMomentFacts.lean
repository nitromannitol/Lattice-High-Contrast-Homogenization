import LatticeHC.Support.AppendixA.CoarseDefs
import LatticeHC.Support.AppendixA.HypMoments

/-!
# Consequences of moment bounds

A moment bound `E[c_e^q + c_e^{-q}] ≤ M` with `q > 0` makes an almost everywhere measurable `c_e`
positive
almost surely and integrable; and `|∫ f - ∫ g| ≤ ∫ ‖f - g‖` in `ℝ≥0∞` form (Appendix A,
`s:homogenization`).
-/

universe u

open MeasureTheory ProbabilityTheory Filter Topology LatticeProb Matrix
open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- Almost sure positivity from a moment bound of positive order, for a coefficient that is
a.e. measurable (the form of `ae_pos_of_momentBound` that holds: without measurability the lower
integral can ignore a non-measurable set where `c_e = 0`). -/
private lemma ae_pos_of_momentBound_of_aemeasurable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {M q : ℝ} {c : Ω → Edge d → ℝ} (h : MomentBound μ c M q) (hq : 0 < q)
    (e : Edge d) (hm : AEMeasurable (fun ω => c ω e) μ) : ∀ᵐ ω ∂μ, 0 < c ω e := by
  have hfin : ∫⁻ ω, ENNReal.ofReal (c ω e) ^ (-q) ∂μ ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.ofReal_ne_top) (h e).2
  have hmf : AEMeasurable (fun ω => ENNReal.ofReal (c ω e) ^ (-q)) μ :=
    (ENNReal.measurable_ofReal.comp_aemeasurable hm).pow_const (-q)
  filter_upwards [ae_lt_top' hmf hfin] with ω hω
  by_contra hc
  rw [ENNReal.ofReal_of_nonpos (not_lt.mp hc), ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr hq)]
    at hω
  exact lt_irrefl _ hω

/-- **Almost sure positivity.** A moment bound of positive order forces `c_e > 0` almost
surely (`0^{-q} = ∞` in `ℝ≥0∞`). This is the only positivity that (H1) gives for the `c_R`. -/
theorem ae_pos_of_momentBound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {M q : ℝ}
    {c : Ω → Edge d → ℝ} (h : MomentBound μ c M q) (hq : 0 < q) (e : Edge d)
    (hm : AEMeasurable (fun ω => c ω e) μ) : ∀ᵐ ω ∂μ, 0 < c ω e :=
  ae_pos_of_momentBound_of_aemeasurable h hq e hm

/-- A first-order moment bound `∫⁻ ofReal (c ω e) ≤ ofReal M` for a positive function on a
probability space forces `0 ≤ M`. -/
private lemma nonneg_of_lintegral_ofReal_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M : ℝ} {g : Ω → ℝ} (hg : ∀ ω, 0 < g ω) (hgm : Measurable g)
    (h : ∫⁻ ω, ENNReal.ofReal (g ω) ∂μ ≤ ENNReal.ofReal M) : 0 ≤ M := by
  by_contra hM
  have hM0 : ENNReal.ofReal M = 0 := ENNReal.ofReal_of_nonpos (not_le.mp hM).le
  have hm : Measurable fun ω => ENNReal.ofReal (g ω) := ENNReal.measurable_ofReal.comp hgm
  rw [hM0, nonpos_iff_eq_zero, lintegral_eq_zero_iff hm] at h
  obtain ⟨ω, hω⟩ := h.exists
  exact absurd (ENNReal.ofReal_eq_zero.mp hω) (not_le.mpr (hg ω))

/-- **First moments as real integrals** (the conclusion of
`integrable_of_hypH1`, for a `MomentBound` of order `1`). -/
theorem integrable_of_momentBound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M : ℝ} {c : Ω → Edge d → ℝ} (hc : ∀ ω e, 0 < c ω e)
    (hcm : ∀ e, Measurable fun ω => c ω e) (h : MomentBound μ c M 1) (e : Edge d) :
    Integrable (fun ω => c ω e) μ ∧ Integrable (fun ω => (c ω e)⁻¹) μ ∧
      ∫ ω, c ω e ∂μ ≤ M ∧ ∫ ω, (c ω e)⁻¹ ∂μ ≤ M := by
  have hpos : ∀ ω, 0 < c ω e := fun ω => hc ω e
  have h1 : ∫⁻ ω, ENNReal.ofReal (c ω e) ∂μ ≤ ENNReal.ofReal M := by
    simpa [ENNReal.rpow_one] using (h e).1
  have hM : 0 ≤ M := nonneg_of_lintegral_ofReal_le hpos (hcm e) h1
  have hmom1 : ∫⁻ ω, ENNReal.ofReal (c ω e) ^ (1 : ℝ) ∂μ ≤ ENNReal.ofReal M ^ (1 : ℝ) :=
    (h e).1
  have hmom2 : ∫⁻ ω, ENNReal.ofReal ((c ω e)⁻¹) ^ (1 : ℝ) ∂μ ≤ ENNReal.ofReal M ^ (1 : ℝ) := by
    calc ∫⁻ ω, ENNReal.ofReal ((c ω e)⁻¹) ^ (1 : ℝ) ∂μ
        = ∫⁻ ω, ENNReal.ofReal (c ω e) ^ (-(1 : ℝ)) ∂μ := by
          refine lintegral_congr fun ω => ?_
          rw [ENNReal.rpow_neg, ← ENNReal.inv_rpow, ← ENNReal.ofReal_inv_of_pos (hpos ω)]
      _ ≤ ENNReal.ofReal M ^ (1 : ℝ) := (h e).2
  have hc0 : 0 ≤ᵐ[μ] fun ω => c ω e :=
    Filter.Eventually.of_forall fun ω => (hpos ω).le
  have hc0' : 0 ≤ᵐ[μ] fun ω => (c ω e)⁻¹ :=
    Filter.Eventually.of_forall fun ω => inv_nonneg.mpr (hpos ω).le
  obtain ⟨hint1, hle1⟩ := integrable_and_integral_le_of_moment (g := fun ω => c ω e) le_rfl hM
    hc0 (hcm e).aestronglyMeasurable hmom1
  obtain ⟨hint2, hle2⟩ := integrable_and_integral_le_of_moment (g := fun ω => (c ω e)⁻¹)
    le_rfl hM hc0' (hcm e).inv.aestronglyMeasurable hmom2
  exact ⟨hint1, hint2, hle1, hle2⟩

/-- Every entry of a real matrix is bounded by its `L²` operator norm. -/
lemma abs_entry_le_l2_opNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    |A i j| ≤ ‖A‖ := by
  have h := Matrix.l2_opNorm_mulVec A (EuclideanSpace.single j (1 : ℝ))
  have h1 : |A i j| ≤ ‖(EuclideanSpace.equiv (Fin n) ℝ).symm
      (A *ᵥ (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin n)))‖ := by
    refine le_trans ?_ (PiLp.norm_apply_le _ i)
    simp
  simpa using h1.trans h

/-- **The scalar means of two nearby random matrices are nearby.** If `E X = x Id` and
`E Y = y Id` with integrable entries, then `|x - y| ≤ E‖X - Y‖`. Route: the `(0, 0)` entries,
`x - y = ∫ (X - Y)₀₀`, `‖∫ f‖ ≤ ∫ ‖f‖` (`norm_integral_le_integral_norm`,
`ofReal_integral_norm_eq_lintegral_enorm`), and `norm_entry_le_entrywise_sup_norm` for the
entries of the matrix (`‖·‖` is the `L²` operator norm; `‖A i j‖ ≤ ‖A‖`, from
`Matrix.l2_opNorm_def` and `EuclideanSpace.norm_eq`/`ContinuousLinearMap.le_opNorm`). -/
theorem abs_sub_le_lintegral_enorm_sub (hd : 1 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (X Y : Ω → Matrix (Fin d) (Fin d) ℝ)
    (hX : ∀ i j, Integrable (fun ω => X ω i j) μ) (hY : ∀ i j, Integrable (fun ω => Y ω i j) μ)
    {x y : ℝ} (hx : ∀ i j, ∫ ω, X ω i j ∂μ = x * (1 : Matrix (Fin d) (Fin d) ℝ) i j)
    (hy : ∀ i j, ∫ ω, Y ω i j ∂μ = y * (1 : Matrix (Fin d) (Fin d) ℝ) i j) :
    ENNReal.ofReal |x - y| ≤ ∫⁻ ω, ‖X ω - Y ω‖ₑ ∂μ := by
  set i0 : Fin d := ⟨0, hd⟩ with hi0
  have hxx : ∫ ω, X ω i0 i0 ∂μ = x := by simpa using hx i0 i0
  have hyy : ∫ ω, Y ω i0 i0 ∂μ = y := by simpa using hy i0 i0
  have hint : Integrable (fun ω => X ω i0 i0 - Y ω i0 i0) μ := (hX i0 i0).sub (hY i0 i0)
  have hxy : x - y = ∫ ω, (X ω i0 i0 - Y ω i0 i0) ∂μ := by
    rw [integral_sub (hX i0 i0) (hY i0 i0), hxx, hyy]
  have h1 : |x - y| ≤ ∫ ω, ‖X ω i0 i0 - Y ω i0 i0‖ ∂μ := by
    rw [← Real.norm_eq_abs, hxy]
    exact norm_integral_le_integral_norm _
  calc ENNReal.ofReal |x - y|
      ≤ ENNReal.ofReal (∫ ω, ‖X ω i0 i0 - Y ω i0 i0‖ ∂μ) := ENNReal.ofReal_le_ofReal h1
    _ = ∫⁻ ω, ‖X ω i0 i0 - Y ω i0 i0‖ₑ ∂μ := ofReal_integral_norm_eq_lintegral_enorm hint
    _ ≤ ∫⁻ ω, ‖X ω - Y ω‖ₑ ∂μ := by
        refine lintegral_mono fun ω => ?_
        rw [← ofReal_norm, ← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.norm_eq_abs]
        simpa using abs_entry_le_l2_opNorm (X ω - Y ω) i0 i0

end LatticeHC

end
