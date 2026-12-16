import LatticeHC.Model
import LatticeHC.Support.AppendixA.CoarseDefs
import LatticeHC.Support.AppendixA.CoarseDuality
import LatticeHC.Support.AppendixA.CoarseFirstRecursion
import LatticeHC.Support.AppendixA.CoarseGeometricDecay
import LatticeHC.Support.AppendixA.CoarseMeasurable
import LatticeHC.Support.AppendixA.CoarseMomentBounds
import LatticeHC.Support.AppendixA.CoarseMomentFacts
import LatticeHC.Support.AppendixA.CoarsePermute
import LatticeHC.Support.AppendixA.CoarseReflect
import LatticeHC.Support.AppendixA.CoarseRestrictMeasurable
import LatticeHC.Support.AppendixA.CoarseSandwichNorm
import LatticeHC.Support.AppendixA.CoarseScaling
import LatticeHC.Support.AppendixA.CoarseSideRate
import LatticeHC.Support.AppendixA.CoarseTranslate
import LatticeHC.Support.AppendixA.CoefficientUpper
import LatticeHC.Support.AppendixA.CoefficientUpperB
import LatticeHC.Support.AppendixA.CorrectorField
import LatticeHC.Support.AppendixA.CubeTiling
import LatticeHC.Support.AppendixA.DiffusivityIdentification
import LatticeHC.Support.AppendixA.ExpectedCubeForms
import LatticeHC.Support.AppendixA.FaceWeight
import LatticeHC.Support.AppendixA.FiniteRangeTransfer
import LatticeHC.Support.AppendixA.HarmonicCoordinate
import LatticeHC.Support.AppendixA.HypMoments
import LatticeHC.Support.AppendixA.MeanProduct
import LatticeHC.Support.AppendixA.Sandwich

/-!
# The corrector flux is divergence-free

The flux `c F_p` of the corrector field has zero divergence almost surely (proof of
`l:diffusivity`, "`L_c v_p = 0` because `F_p` is orthogonal to `𝒢`"): orthogonality to the gradients
of bounded functions, the measure-preserving shift and stationarity give `E[φ div] = 0` for every
bounded `φ`.
-/

open MeasureTheory ProbabilityTheory Filter Topology LatticeProb Matrix
open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- Change of variables for the measure-preserving map `τ_x`: `∫ f(τ_x ω) = ∫ f` for measurable
`f`. -/
theorem integral_comp_act {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (τ : LatticeAction d μ) (x : Site d) {f : Ω → ℝ} (hf : Measurable f) :
    ∫ ω, f (τ.act x ω) ∂μ = ∫ ω, f ω ∂μ := by
  have h := integral_map (τ.measurable_act x).aemeasurable (f := f)
    (by rw [τ.map_act x]; exact hf.aestronglyMeasurable)
  rw [τ.map_act x] at h
  exact h.symm

/-- The shift of a pairing: `E[g · φ∘τ_x] = E[g∘τ_{-x} · φ]` for measurable `g`, `φ`. -/
theorem integral_mul_comp_act {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (τ : LatticeAction d μ) (x : Site d) {g φ : Ω → ℝ} (hg : Measurable g)
    (hφ : Measurable φ) :
    ∫ ω, g ω * φ (τ.act x ω) ∂μ = ∫ ω, g (τ.act (-x) ω) * φ ω ∂μ := by
  have hm : Measurable fun ω => g ω * φ (τ.act x ω) :=
    hg.mul (hφ.comp (τ.measurable_act x))
  rw [← integral_comp_act τ (-x) hm]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only [← τ.act_add, add_neg_cancel, τ.act_zero]

/-- Composition with the measure-preserving map `τ_x` preserves integrability. -/
theorem integrable_comp_act {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (τ : LatticeAction d μ) (x : Site d) {g : Ω → ℝ} (hg : Integrable g μ) :
    Integrable (fun ω => g (τ.act x ω)) μ :=
  (MeasurePreserving.integrable_comp (⟨τ.measurable_act x, τ.map_act x⟩ : MeasurePreserving
    (τ.act x) μ μ) hg.aestronglyMeasurable).2 hg

/-- The flux `c_{0,j} F_j` of a representative of the corrected field is integrable, without any
integrability of `c⁻¹`: `|c F| = √c |G| ≤ (c + G²)/2` where `G = √c F ∈ L²`. -/
theorem corrector_flux_integrable
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (τ : LatticeAction d μ) {c : Ω → Edge d → ℝ} (hc : ∀ ω e, 0 < c ω e)
    (hcm : ∀ e, Measurable fun ω => c ω e) (hint : ∀ j, Integrable (fun ω => c ω (0, j)) μ)
    (p : Fin d → ℝ) {F : Ω → Fin d → ℝ} (hFm : ∀ j, Measurable fun ω => F ω j)
    (hF : ∀ j, (fun ω => Real.sqrt (c ω (0, j)) * F ω j) =ᵐ[μ]
      fun ω => (correctedField τ c hcm hint p : Ω → EuclideanSpace ℝ (Fin d)) ω j) (j : Fin d) :
    Integrable (fun ω => c ω (0, j) * F ω j) μ := by
  set G := correctedField τ c hcm hint p
  have hGm : Measurable fun ω => (G : Ω → EuclideanSpace ℝ (Fin d)) ω j :=
    (PiLp.continuous_apply 2 _ j).measurable.comp (Lp.stronglyMeasurable G).measurable
  have hG2 : Integrable (fun ω => ((G : Ω → EuclideanSpace ℝ (Fin d)) ω j) ^ 2) μ :=
    ((Lp.memLp G).of_le hGm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ => PiLp.norm_apply_le _ j)).integrable_sq
  have hcF2 : Integrable (fun ω => c ω (0, j) * F ω j ^ 2) μ := by
    refine hG2.congr ?_
    filter_upwards [hF j] with ω hω
    rw [← hω, mul_pow, Real.sq_sqrt (hc ω _).le]
  refine Integrable.mono' (((hint j).add hcF2).div_const 2)
    ((hcm (0, j)).mul (hFm j)).aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hc ω _)]
  have h : 0 ≤ c ω (0, j) * (1 - |F ω j|) ^ 2 := mul_nonneg (hc ω _).le (sq_nonneg _)
  have h' : c ω (0, j) * (1 - |F ω j|) ^ 2 =
      c ω (0, j) - 2 * (c ω (0, j) * |F ω j|) + c ω (0, j) * F ω j ^ 2 := by
    rw [← sq_abs (F ω j)]
    ring
  simp only [Pi.add_apply]
  linarith

/-- `E Σ_j c_{0,j} F_j (φ∘τ_{e_j} - φ) = 0` for bounded measurable `φ`: the corrected field is
orthogonal to the gradient `∇φ`, which lies in `gradientSubspace`. -/
theorem corrector_flux_orthogonal
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (τ : LatticeAction d μ) {c : Ω → Edge d → ℝ} (hc : ∀ ω e, 0 < c ω e)
    (hcm : ∀ e, Measurable fun ω => c ω e) (hint : ∀ j, Integrable (fun ω => c ω (0, j)) μ)
    (p : Fin d → ℝ) {F : Ω → Fin d → ℝ}
    (hF : ∀ j, (fun ω => Real.sqrt (c ω (0, j)) * F ω j) =ᵐ[μ]
      fun ω => (correctedField τ c hcm hint p : Ω → EuclideanSpace ℝ (Fin d)) ω j)
    {φ : Ω → ℝ} (hφ : Measurable φ) (hb : ∃ C, ∀ ω, |φ ω| ≤ C) :
    ∫ ω, ∑ j, c ω (0, j) * F ω j * (φ (τ.act (unit j) ω) - φ ω) ∂μ = 0 := by
  set G := correctedField τ c hcm hint p
  have hΦ : (memLp_sqrtWeighted_grad τ hcm hint hφ hb).toLp _ ∈ gradientSubspace τ c hcm hint :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨φ, hφ, hb, rfl⟩)
  have hG : G ∈ (gradientSubspace τ c hcm hint)ᗮ := Submodule.sub_starProjection_mem_orthogonal _
  have h0 := Submodule.inner_left_of_mem_orthogonal hΦ hG
  rw [L2.inner_def] at h0
  rw [← h0]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (memLp_sqrtWeighted_grad τ hcm hint hφ hb),
    ae_all_iff.2 hF] with ω h1 h2
  rw [h1, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [sqrtWeighted, stationaryGrad, WithLp.ofLp_toLp, RCLike.inner_apply, conj_trivial]
  rw [← h2 j]
  have hs := Real.mul_self_sqrt (hc ω (0, j)).le
  linear_combination (-(F ω j * (φ (τ.act (unit j) ω) - φ ω))) * hs

/-- **The corrector flux has zero divergence** (proof of `l:diffusivity`,
"`L_c v_p = 0` because `F_p` is orthogonal to `𝒢`"). `⟨F_p, ∇φ⟩_c = 0` for bounded `φ`
(`F_p ⊥ 𝒢`), i.e. `E Σ_j c_{0,j}F_j (φ∘τ_{e_j} - φ) = 0`; by `map_act` and stationarity of `c`
(`c ω (-e_j, j) = c(τ_{-e_j}ω)(0, j)`) this is `E[φ · div] = 0` for the flux divergence, for every
bounded `φ`, so `div = 0` almost surely (`ae_eq_zero_of_forall_setIntegral_eq_zero` on indicators,
integrability from `corrector_integrable`). -/
theorem corrector_div
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (τ : LatticeAction d μ) {c : Ω → Edge d → ℝ} (hc : ∀ ω e, 0 < c ω e)
    (hcm : ∀ e, Measurable fun ω => c ω e) (hint : ∀ j, Integrable (fun ω => c ω (0, j)) μ)
    (p : Fin d → ℝ) (hst : IsStationary τ c)
    {F : Ω → Fin d → ℝ} (hFm : ∀ j, Measurable fun ω => F ω j)
    (hF : ∀ j, (fun ω => Real.sqrt (c ω (0, j)) * F ω j) =ᵐ[μ]
      fun ω => (correctedField τ c hcm hint p : Ω → EuclideanSpace ℝ (Fin d)) ω j) :
    ∀ᵐ ω ∂μ, ∑ j, (c ω (0, j) * F ω j - c ω (-unit j, j) * F (τ.act (-unit j) ω) j) = 0 := by
  classical
  set g : Fin d → Ω → ℝ := fun j ω => c ω (0, j) * F ω j with hg_def
  have hgm : ∀ j, Measurable (g j) := fun j => (hcm (0, j)).mul (hFm j)
  have hgi : ∀ j, Integrable (g j) μ := corrector_flux_integrable τ hc hcm hint p hFm hF
  have hshift : ∀ j, (fun ω => c ω (-unit j, j) * F (τ.act (-unit j) ω) j) =ᵐ[μ]
      fun ω => g j (τ.act (-unit j) ω) := by
    intro j
    filter_upwards [hst (-unit j) (0, j)] with ω hω
    simp only [add_zero] at hω
    simp only [hg_def, hω]
  set D : Ω → ℝ := fun ω => ∑ j, (g j ω - g j (τ.act (-unit j) ω)) with hD_def
  have hDae : (fun ω => ∑ j, (c ω (0, j) * F ω j -
      c ω (-unit j, j) * F (τ.act (-unit j) ω) j)) =ᵐ[μ] D := by
    filter_upwards [ae_all_iff.2 hshift] with ω hω
    exact Finset.sum_congr rfl fun j _ => by rw [hω j]
  have hDi : Integrable D μ :=
    integrable_finsetSum _ fun j _ => (hgi j).sub (integrable_comp_act τ _ (hgi j))
  have hD0 : D =ᵐ[μ] 0 := by
    refine hDi.ae_eq_zero_of_forall_setIntegral_eq_zero fun A hA _ => ?_
    set φ : Ω → ℝ := A.indicator fun _ => 1 with hφ_def
    have hφm : Measurable φ := measurable_const.indicator hA
    have hφb : ∀ ω, |φ ω| ≤ 1 := fun ω => by
      by_cases h : ω ∈ A <;> simp [hφ_def, h]
    have hφn : ∀ ω, ‖φ ω‖ ≤ 1 := fun ω => by rw [Real.norm_eq_abs]; exact hφb ω
    have horth := corrector_flux_orthogonal τ hc hcm hint p hF hφm ⟨1, hφb⟩
    have hint1 : ∀ j, Integrable (fun ω => g j ω * φ (τ.act (unit j) ω)) μ := fun j =>
      (hgi j).mul_bdd (hφm.comp (τ.measurable_act _)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => hφn _)
    have hint2 : ∀ j, Integrable (fun ω => g j ω * φ ω) μ := fun j =>
      (hgi j).mul_bdd hφm.aestronglyMeasurable (Filter.Eventually.of_forall hφn)
    have hint3 : ∀ j, Integrable (fun ω => g j (τ.act (-unit j) ω) * φ ω) μ := fun j =>
      (integrable_comp_act τ _ (hgi j)).mul_bdd hφm.aestronglyMeasurable
        (Filter.Eventually.of_forall hφn)
    have e1 : ∫ ω, ∑ j, c ω (0, j) * F ω j * (φ (τ.act (unit j) ω) - φ ω) ∂μ =
        ∑ j, ((∫ ω, g j (τ.act (-unit j) ω) * φ ω ∂μ) - ∫ ω, g j ω * φ ω ∂μ) := by
      have hfun : (fun ω => ∑ j, c ω (0, j) * F ω j * (φ (τ.act (unit j) ω) - φ ω)) =
          fun ω => ∑ j, (g j ω * φ (τ.act (unit j) ω) - g j ω * φ ω) := by
        funext ω
        exact Finset.sum_congr rfl fun j _ => by simp only [hg_def]; ring
      have hsum : ∀ j ∈ (Finset.univ : Finset (Fin d)), Integrable
          (fun ω => g j ω * φ (τ.act (unit j) ω) - g j ω * φ ω) μ := fun j _ =>
        (hint1 j).sub (hint2 j)
      rw [hfun, integral_finsetSum _ hsum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_sub (hint1 j) (hint2 j), integral_mul_comp_act τ (unit j) (hgm j) hφm]
    have e2 : ∫ ω, φ ω * D ω ∂μ =
        ∑ j, ((∫ ω, g j ω * φ ω ∂μ) - ∫ ω, g j (τ.act (-unit j) ω) * φ ω ∂μ) := by
      have hfun : (fun ω => φ ω * D ω) = fun ω => ∑ j,
          (g j ω * φ ω - g j (τ.act (-unit j) ω) * φ ω) := by
        funext ω
        simp only [hD_def, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      have hsum : ∀ j ∈ (Finset.univ : Finset (Fin d)), Integrable
          (fun ω => g j ω * φ ω - g j (τ.act (-unit j) ω) * φ ω) μ := fun j _ =>
        (hint2 j).sub (hint3 j)
      rw [hfun, integral_finsetSum _ hsum]
      exact Finset.sum_congr rfl fun j _ => integral_sub (hint2 j) (hint3 j)
    have e3 : ∫ x in A, D x ∂μ = ∫ ω, φ ω * D ω ∂μ := by
      rw [← integral_indicator hA]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      by_cases h : ω ∈ A <;> simp [hφ_def, h]
    rw [e3, e2]
    rw [e1] at horth
    simp only [Finset.sum_sub_distrib] at horth ⊢
    linarith
  filter_upwards [hDae, hD0] with ω h1 h2
  rw [h1]
  exact h2

end LatticeHC

end
