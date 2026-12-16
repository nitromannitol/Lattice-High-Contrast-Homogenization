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
# The mean of the corrector field

The corrector field `F_p = (Id − Π)p` has mean `p` when `E c_{0,j}⁻¹ < ∞` (proof of
`l:diffusivity`): the field `c_{0,j}^{-1/2} e_j` is in `L²` and orthogonal to the gradients of
bounded functions, hence to their closure, and pairing it with `F_p` gives `E F_{p,j}`.
-/

open MeasureTheory ProbabilityTheory Filter Topology LatticeProb Matrix
open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- The gradient `φ ∘ τ_x - φ` of a bounded measurable function has mean zero, by invariance of
`μ` under `τ_x`. -/
private lemma integral_act_sub_self {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (τ : LatticeAction d μ) {φ : Ω → ℝ} (hφ : Measurable φ)
    (hb : ∃ C, ∀ ω, |φ ω| ≤ C) (x : Site d) :
    ∫ ω, (φ (τ.act x ω) - φ ω) ∂μ = 0 := by
  obtain ⟨C, hC⟩ := hb
  have hint : Integrable φ μ :=
    Integrable.of_bound hφ.aestronglyMeasurable C (Filter.Eventually.of_forall fun ω => hC ω)
  have hint' : Integrable (fun ω => φ (τ.act x ω)) μ := by
    refine Integrable.of_bound (hφ.comp (τ.measurable_act x)).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun ω => hC _)
  have hmap : ∫ ω, φ (τ.act x ω) ∂μ = ∫ ω, φ ω ∂μ := by
    have h := integral_map (τ.measurable_act x).aemeasurable (f := φ)
      (by rw [τ.map_act x]; exact hφ.aestronglyMeasurable)
    rw [τ.map_act x] at h
    exact h.symm
  rw [integral_sub hint' hint, hmap, sub_self]

/-- The random vector `ω ↦ c_{0,j}^{-1/2} e_j` lies in `L²` when `E c_{0,j}⁻¹ < ∞`. -/
private lemma memLp_inv_sqrt_single {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Ω → Edge d → ℝ} (hc : ∀ ω e, 0 < c ω e) (hcm : ∀ e, Measurable fun ω => c ω e)
    (hint' : ∀ j, Integrable (fun ω => (c ω (0, j))⁻¹) μ) (j : Fin d) :
    MemLp (fun ω => (Real.sqrt (c ω (0, j)))⁻¹ • EuclideanSpace.single j (1 : ℝ)) 2 μ := by
  have hmeas : Measurable
      (fun ω => (Real.sqrt (c ω (0, j)))⁻¹ • EuclideanSpace.single j (1 : ℝ)) :=
    ((Real.continuous_sqrt.measurable.comp (hcm (0, j))).inv).smul_const _
  rw [memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable]
  refine (hint' j).congr (Filter.Eventually.of_forall fun ω => ?_)
  simp only [norm_smul, PiLp.norm_single, norm_one, mul_one, norm_inv, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (hc ω _).le]

/-- Pairing with `c_{0,j}^{-1/2} e_j` evaluates `E[G_j / √c_{0,j}]`. -/
private lemma inner_inv_sqrt_single {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Ω → Edge d → ℝ} (hc : ∀ ω e, 0 < c ω e) (hcm : ∀ e, Measurable fun ω => c ω e)
    (hint' : ∀ j, Integrable (fun ω => (c ω (0, j))⁻¹) μ) (j : Fin d)
    (G : Lp (EuclideanSpace ℝ (Fin d)) 2 μ) :
    inner ℝ ((memLp_inv_sqrt_single hc hcm hint' j).toLp _) G =
      ∫ ω, (G : Ω → EuclideanSpace ℝ (Fin d)) ω j / Real.sqrt (c ω (0, j)) ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (memLp_inv_sqrt_single hc hcm hint' j)] with ω h1
  rw [h1]
  simp [real_inner_smul_left, div_eq_inv_mul, EuclideanSpace.inner_single_left]

/-- The vector `c_{0,j}^{-1/2} e_j` is orthogonal to the gradient subspace: `E[∇_j φ] = 0` for
bounded measurable `φ`, and a continuous functional vanishing on a set vanishes on the closure of
its span. -/
private lemma inv_sqrt_single_mem_orthogonal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (τ : LatticeAction d μ) {c : Ω → Edge d → ℝ}
    (hc : ∀ ω e, 0 < c ω e) (hcm : ∀ e, Measurable fun ω => c ω e)
    (hint : ∀ j, Integrable (fun ω => c ω (0, j)) μ)
    (hint' : ∀ j, Integrable (fun ω => (c ω (0, j))⁻¹) μ) (j : Fin d) :
    (memLp_inv_sqrt_single hc hcm hint' j).toLp _ ∈ (gradientSubspace τ c hcm hint)ᗮ := by
  set H := (memLp_inv_sqrt_single hc hcm hint' j).toLp _ with hH
  unfold gradientSubspace
  rw [Submodule.orthogonal_closure, Submodule.mem_orthogonal']
  have hle : Submodule.span ℝ {G | ∃ (φ : Ω → ℝ) (hφ : Measurable φ)
      (hb : ∃ C, ∀ ω, |φ ω| ≤ C),
      G = (memLp_sqrtWeighted_grad τ hcm hint hφ hb).toLp _} ≤
      LinearMap.ker (innerSL ℝ H : _ →L[ℝ] ℝ).toLinearMap := by
    rw [Submodule.span_le]
    rintro G ⟨φ, hφ, hb, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
      hH, inner_inv_sqrt_single hc hcm hint']
    rw [← integral_act_sub_self τ hφ hb (unit j)]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_sqrtWeighted_grad τ hcm hint hφ hb)] with ω h1
    rw [h1]
    have h2 : 0 < Real.sqrt (c ω (0, j)) := Real.sqrt_pos.2 (hc ω _)
    simp only [sqrtWeighted, stationaryGrad, WithLp.ofLp_toLp]
    field_simp
  intro u hu
  exact hle hu

/-- **The corrector field has mean `p`** (proof of `l:diffusivity`,
"`E F_p = p`"). `F_p = p - Π p` and the functional `G ↦ E[G_j/√c_{0,j}]` is continuous on `L²`
(`|E[G_j/√c]| ≤ ‖G‖₂ (E c⁻¹)^{1/2}`, Cauchy–Schwarz) and vanishes on the gradients of bounded `φ`
(`E[φ∘τ_{e_j} - φ] = 0` by `map_act`), hence on their closure (`gradientSubspace`,
`Submodule.topologicalClosure`, `Submodule.starProjection_apply`/`orthogonalProjection` range). -/
theorem corrector_mean
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (τ : LatticeAction d μ) {c : Ω → Edge d → ℝ} (hc : ∀ ω e, 0 < c ω e)
    (hcm : ∀ e, Measurable fun ω => c ω e) (hint : ∀ j, Integrable (fun ω => c ω (0, j)) μ)
    (p : Fin d → ℝ)
    (hint' : ∀ j, Integrable (fun ω => (c ω (0, j))⁻¹) μ)
    {F : Ω → Fin d → ℝ}
    (hF : ∀ j, (fun ω => Real.sqrt (c ω (0, j)) * F ω j) =ᵐ[μ]
      fun ω => (correctedField τ c hcm hint p : Ω → EuclideanSpace ℝ (Fin d)) ω j) :
    ∀ j, ∫ ω, F ω j ∂μ = p j := by
  intro j
  have hH := inv_sqrt_single_mem_orthogonal τ hc hcm hint hint' j
  have hproj : (gradientSubspace τ c hcm hint).starProjection
      ((memLp_sqrtWeighted_const hcm hint p).toLp _) ∈ gradientSubspace τ c hcm hint :=
    Submodule.starProjection_apply_mem _ _
  have h1 : inner ℝ ((memLp_inv_sqrt_single hc hcm hint' j).toLp _)
      (correctedField τ c hcm hint p) = ∫ ω, F ω j ∂μ := by
    rw [inner_inv_sqrt_single hc hcm hint']
    refine integral_congr_ae ?_
    filter_upwards [hF j] with ω h
    have h2 : 0 < Real.sqrt (c ω (0, j)) := Real.sqrt_pos.2 (hc ω _)
    rw [← h]
    field_simp
  have h2 : inner ℝ ((memLp_inv_sqrt_single hc hcm hint' j).toLp _)
      (correctedField τ c hcm hint p) = p j := by
    have hcf : correctedField τ c hcm hint p = (memLp_sqrtWeighted_const hcm hint p).toLp _ -
        (gradientSubspace τ c hcm hint).starProjection
          ((memLp_sqrtWeighted_const hcm hint p).toLp _) := rfl
    rw [hcf, inner_sub_right, Submodule.inner_left_of_mem_orthogonal hproj hH, sub_zero,
      inner_inv_sqrt_single hc hcm hint']
    have h3 := MemLp.coeFn_toLp (memLp_sqrtWeighted_const hcm hint p)
    rw [integral_congr_ae (g := fun _ => p j)]
    · simp
    · filter_upwards [h3] with ω h
      have h2 : 0 < Real.sqrt (c ω (0, j)) := Real.sqrt_pos.2 (hc ω _)
      rw [h]
      simp only [sqrtWeighted, WithLp.ofLp_toLp]
      field_simp
  rw [← h1, h2]

end LatticeHC

end
