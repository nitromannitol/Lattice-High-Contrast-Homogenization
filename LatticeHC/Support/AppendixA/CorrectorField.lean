import LatticeHC.Support.AppendixA.CoarseDefs

/-!
# The corrected field and its flux

For stationary conductances with integrable coordinates, the corrected gradient field `p + ∇φ_p` of
the corrector exists in `L²`, is integrable, and its flux `E[c (p + ∇φ_p)]` is the effective
conductivity applied to `p` (`l:diffusivity`).
-/

universe u

open MeasureTheory ProbabilityTheory Filter Topology LatticeProb Matrix
open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- The `j`th coordinate of the function representing an element of `L²(Ω; ℝ^d)` is measurable. -/
private lemma measurable_corrector_coord {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (G : Lp (EuclideanSpace ℝ (Fin d)) 2 μ) (j : Fin d) :
    Measurable fun ω => (G : Ω → EuclideanSpace ℝ (Fin d)) ω j :=
  (PiLp.continuous_apply 2 _ j).measurable.comp (Lp.stronglyMeasurable G).measurable

/-- The `j`th coordinate of an element of `L²(Ω; ℝ^d)` belongs to `L²(Ω)`. -/
private lemma memLp_corrector_coord {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (G : Lp (EuclideanSpace ℝ (Fin d)) 2 μ) (j : Fin d) :
    MemLp (fun ω => (G : Ω → EuclideanSpace ℝ (Fin d)) ω j) 2 μ :=
  (Lp.memLp G).of_le (measurable_corrector_coord G j).aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ => PiLp.norm_apply_le _ j)

/-- `|f| ≤ (x f² + x⁻¹) / 2` for `x > 0`. -/
private lemma abs_le_half_mul_sq_add_inv {x f : ℝ} (hx : 0 < x) :
    |f| ≤ (x * f ^ 2 + x⁻¹) / 2 := by
  have h : 0 ≤ x * (|f| - x⁻¹) ^ 2 := mul_nonneg hx.le (sq_nonneg _)
  have h' : x * (|f| - x⁻¹) ^ 2 = x * f ^ 2 - 2 * |f| + x⁻¹ := by
    rw [← sq_abs f]
    field_simp
    ring
  linarith

/-- `|x f| ≤ (x + x f²) / 2` for `x > 0`. -/
private lemma abs_mul_le_half_add_mul_sq {x f : ℝ} (hx : 0 < x) :
    |x * f| ≤ (x + x * f ^ 2) / 2 := by
  have h : 0 ≤ x * (1 - |f|) ^ 2 := mul_nonneg hx.le (sq_nonneg _)
  have h' : x * (1 - |f|) ^ 2 = x - 2 * (x * |f|) + x * f ^ 2 := by
    rw [← sq_abs f]
    ring
  rw [abs_mul, abs_of_pos hx]
  linarith

/-- The map `q ↦ (√c_{0,j} q_j)_j ∈ L²(Ω; ℝ^d)` is linear. -/
private def sqrtWeightedConstLinear {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Ω → Edge d → ℝ} (hcm : ∀ e, Measurable fun ω => c ω e)
    (hint : ∀ j, Integrable (fun ω => c ω (0, j)) μ) :
    (Fin d → ℝ) →ₗ[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2 μ where
  toFun q := (memLp_sqrtWeighted_const hcm hint q).toLp _
  map_add' q q' := by
    rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
    filter_upwards with ω
    ext j
    simp only [sqrtWeighted, Pi.add_apply, WithLp.ofLp_toLp, WithLp.ofLp_add]
    ring
  map_smul' a q := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
    filter_upwards with ω
    ext j
    simp only [sqrtWeighted, Pi.smul_apply, WithLp.ofLp_toLp, WithLp.ofLp_smul, smul_eq_mul]
    ring

/-- `q ↦ G^q = (Id - Π) q` is linear: `G^p = Σ_i p_i G^{e_i}`. -/
private lemma correctedField_eq_sum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (τ : LatticeAction d μ) {c : Ω → Edge d → ℝ}
    (hcm : ∀ e, Measurable fun ω => c ω e) (hint : ∀ j, Integrable (fun ω => c ω (0, j)) μ)
    (p : Fin d → ℝ) :
    correctedField τ c hcm hint p =
      ∑ i, p i • correctedField τ c hcm hint (Pi.single i 1) := by
  let Gl : (Fin d → ℝ) →ₗ[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2 μ :=
    sqrtWeightedConstLinear hcm hint -
      ((gradientSubspace τ c hcm hint).starProjection : _ →L[ℝ] _).toLinearMap ∘ₗ
        sqrtWeightedConstLinear hcm hint
  have hG : ∀ q, correctedField τ c hcm hint q = Gl q := fun q => rfl
  rw [hG, LinearMap.pi_apply_eq_sum_univ Gl p]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hG]
  congr 2
  funext j
  simp [Pi.single_apply, eq_comm]

/-- `(A_* p)_j = ⟪G^{e_j}, G^p⟫`, by linearity of `q ↦ G^q`. -/
private lemma effConductivity_mulVec_apply {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (τ : LatticeAction d μ) {c : Ω → Edge d → ℝ}
    (hcm : ∀ e, Measurable fun ω => c ω e) (hint : ∀ j, Integrable (fun ω => c ω (0, j)) μ)
    (p : Fin d → ℝ) (j : Fin d) :
    (effConductivity τ c hcm hint *ᵥ p) j =
      inner ℝ (correctedField τ c hcm hint (Pi.single j 1)) (correctedField τ c hcm hint p) := by
  rw [correctedField_eq_sum τ hcm hint p, inner_sum]
  simp only [real_inner_smul_right, Matrix.mulVec, dotProduct, effConductivity]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- `G^p ⊥ Π P`: `⟪G^p, G^q⟫ = ⟪G^p, (√c_{0,j} q_j)_j⟫`. -/
private lemma inner_correctedField_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (τ : LatticeAction d μ) {c : Ω → Edge d → ℝ}
    (hcm : ∀ e, Measurable fun ω => c ω e) (hint : ∀ j, Integrable (fun ω => c ω (0, j)) μ)
    (p q : Fin d → ℝ) :
    inner ℝ (correctedField τ c hcm hint p) (correctedField τ c hcm hint q) =
      inner ℝ (correctedField τ c hcm hint p) ((memLp_sqrtWeighted_const hcm hint q).toLp _) := by
  have h1 : correctedField τ c hcm hint p ∈ (gradientSubspace τ c hcm hint)ᗮ :=
    Submodule.sub_starProjection_mem_orthogonal _
  have h2 : (gradientSubspace τ c hcm hint).starProjection
      ((memLp_sqrtWeighted_const hcm hint q).toLp _) ∈ gradientSubspace τ c hcm hint :=
    Submodule.starProjection_apply_mem _ _
  have hq : correctedField τ c hcm hint q = (memLp_sqrtWeighted_const hcm hint q).toLp _ -
      (gradientSubspace τ c hcm hint).starProjection
        ((memLp_sqrtWeighted_const hcm hint q).toLp _) := rfl
  rw [hq, inner_sub_right, Submodule.inner_left_of_mem_orthogonal h2 h1, sub_zero]

/-- `⟪G^p, (√c_{0,j} (e_j)_i)_i⟫ = E c_{0,j} F_j` for a representative `F` of `G^p`. -/
private lemma inner_correctedField_weighted {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (τ : LatticeAction d μ) {c : Ω → Edge d → ℝ} (hc : ∀ ω e, 0 < c ω e)
    (hcm : ∀ e, Measurable fun ω => c ω e) (hint : ∀ j, Integrable (fun ω => c ω (0, j)) μ)
    (p : Fin d → ℝ) {F : Ω → Fin d → ℝ}
    (hF : ∀ j, (fun ω => Real.sqrt (c ω (0, j)) * F ω j) =ᵐ[μ]
      fun ω => (correctedField τ c hcm hint p : Ω → EuclideanSpace ℝ (Fin d)) ω j) (j : Fin d) :
    inner ℝ (correctedField τ c hcm hint p)
        ((memLp_sqrtWeighted_const hcm hint (Pi.single j 1)).toLp _) =
      ∫ ω, c ω (0, j) * F ω j ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (memLp_sqrtWeighted_const hcm hint (Pi.single j 1)), hF j]
    with ω h1 h2
  rw [h1]
  simp [PiLp.inner_apply, sqrtWeighted, Pi.single_apply]
  rw [← h2, ← mul_assoc, Real.mul_self_sqrt (hc ω _).le]

/-- `⟪G^p, G^p⟫ = Σ_j E c_{0,j} F_j²` for a representative `F` of `G^p`. -/
private lemma inner_correctedField_self {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (τ : LatticeAction d μ) {c : Ω → Edge d → ℝ} (hc : ∀ ω e, 0 < c ω e)
    (hcm : ∀ e, Measurable fun ω => c ω e) (hint : ∀ j, Integrable (fun ω => c ω (0, j)) μ)
    (p : Fin d → ℝ) {F : Ω → Fin d → ℝ}
    (hF : ∀ j, (fun ω => Real.sqrt (c ω (0, j)) * F ω j) =ᵐ[μ]
      fun ω => (correctedField τ c hcm hint p : Ω → EuclideanSpace ℝ (Fin d)) ω j) :
    inner ℝ (correctedField τ c hcm hint p) (correctedField τ c hcm hint p) =
      ∑ j, ∫ ω, c ω (0, j) * F ω j ^ 2 ∂μ := by
  rw [L2.inner_def]
  have hsq : ∀ ω, inner ℝ ((correctedField τ c hcm hint p : Ω → EuclideanSpace ℝ (Fin d)) ω)
      ((correctedField τ c hcm hint p : Ω → EuclideanSpace ℝ (Fin d)) ω) =
      ∑ j, ((correctedField τ c hcm hint p : Ω → EuclideanSpace ℝ (Fin d)) ω j) ^ 2 := by
    intro ω
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [sq]
  simp_rw [hsq]
  rw [integral_finsetSum _ fun j _ => (memLp_corrector_coord _ j).integrable_sq]
  refine Finset.sum_congr rfl fun j _ => integral_congr_ae ?_
  filter_upwards [hF j] with ω h
  rw [← h, mul_pow, Real.sq_sqrt (hc ω _).le]

/-- **A measurable representative of the corrector field.** `G = correctedField τ c hcm hint
p ∈ L²(Ω; ℝ^d)` is represented by a measurable map, and `F_j = G_j / √c_{0,j}` (`c > 0`) is
measurable with `√c_{0,j} F_j = G_j` almost surely. Route: `Lp.stronglyMeasurable`,
`Measurable.div`. -/
theorem exists_corrector_field
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (τ : LatticeAction d μ) {c : Ω → Edge d → ℝ} (hc : ∀ ω e, 0 < c ω e)
    (hcm : ∀ e, Measurable fun ω => c ω e) (hint : ∀ j, Integrable (fun ω => c ω (0, j)) μ)
    (p : Fin d → ℝ) :
    ∃ F : Ω → Fin d → ℝ, (∀ j, Measurable fun ω => F ω j) ∧
      ∀ j, (fun ω => Real.sqrt (c ω (0, j)) * F ω j) =ᵐ[μ]
        fun ω => (correctedField τ c hcm hint p : Ω → EuclideanSpace ℝ (Fin d)) ω j := by
  refine ⟨fun ω j => (correctedField τ c hcm hint p : Ω → EuclideanSpace ℝ (Fin d)) ω j /
    Real.sqrt (c ω (0, j)), fun j => ?_, fun j => ?_⟩
  · exact (measurable_corrector_coord _ j).div
      (Real.continuous_sqrt.measurable.comp (hcm (0, j)))
  · filter_upwards with ω
    have h : 0 < Real.sqrt (c ω (0, j)) := Real.sqrt_pos.2 (hc ω _)
    field_simp

/-- **Integrability of the corrector field.** `F_j`, `c_{0,j} F_j²`, `c_{0,j} F_j` are
integrable. Route: `G_j = √c_{0,j} F_j ∈ L²` (`Lp.memLp`), so `c F² = G²` is integrable; `|cF| =
√c |G| ≤ (c + G²)/2` and `|F| = |G|/√c ≤ (G² + c⁻¹)/2` (`two_mul_le_add_sq`), with `hint`,
`hint'`. -/
theorem corrector_integrable
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (τ : LatticeAction d μ) {c : Ω → Edge d → ℝ} (hc : ∀ ω e, 0 < c ω e)
    (hcm : ∀ e, Measurable fun ω => c ω e) (hint : ∀ j, Integrable (fun ω => c ω (0, j)) μ)
    (p : Fin d → ℝ)
    (hint' : ∀ j, Integrable (fun ω => (c ω (0, j))⁻¹) μ)
    {F : Ω → Fin d → ℝ} (hFm : ∀ j, Measurable fun ω => F ω j)
    (hF : ∀ j, (fun ω => Real.sqrt (c ω (0, j)) * F ω j) =ᵐ[μ]
      fun ω => (correctedField τ c hcm hint p : Ω → EuclideanSpace ℝ (Fin d)) ω j) :
    ∀ j, Integrable (fun ω => F ω j) μ ∧ Integrable (fun ω => c ω (0, j) * F ω j ^ 2) μ ∧
      Integrable (fun ω => c ω (0, j) * F ω j) μ := by
  intro j
  have hG2 : Integrable (fun ω => ((correctedField τ c hcm hint p :
      Ω → EuclideanSpace ℝ (Fin d)) ω j) ^ 2) μ :=
    (memLp_corrector_coord _ j).integrable_sq
  have hcF2 : Integrable (fun ω => c ω (0, j) * F ω j ^ 2) μ := by
    refine hG2.congr ?_
    filter_upwards [hF j] with ω hω
    rw [← hω, mul_pow, Real.sq_sqrt (hc ω _).le]
  have hcm' : Measurable fun ω => c ω (0, j) := hcm _
  refine ⟨?_, hcF2, ?_⟩
  · refine Integrable.mono' ((hcF2.add (hint' j)).div_const 2) (hFm j).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]
    exact abs_le_half_mul_sq_add_inv (hc ω _)
  · refine Integrable.mono' (((hint j).add hcF2).div_const 2)
      (hcm'.mul (hFm j)).aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]
    exact abs_mul_le_half_add_mul_sq (hc ω _)

/-- **Energy and flux identities** (proof of `l:diffusivity`). With
`G^q = correctedField … q`: `p·A_*p = ⟨G^p, G^p⟩ = Σ_j E c_{0,j}F_j²` (`A_*` has the entries
`⟨G^{e_i}, G^{e_j}⟩`, and `q ↦ G^q` is linear), and
`(A_*p)_j = ⟨G^p, G^{e_j}⟩ = ⟨G^p, √c_{0,j} e_j⟩ = E c_{0,j} F_j` because
`G^p ⊥ Π P` (`Submodule.sub_starProjection_mem_orthogonal`, `inner_sub_left`). -/
theorem corrector_flux
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (τ : LatticeAction d μ) {c : Ω → Edge d → ℝ} (hc : ∀ ω e, 0 < c ω e)
    (hcm : ∀ e, Measurable fun ω => c ω e) (hint : ∀ j, Integrable (fun ω => c ω (0, j)) μ)
    (p : Fin d → ℝ)
    {F : Ω → Fin d → ℝ}
    (hF : ∀ j, (fun ω => Real.sqrt (c ω (0, j)) * F ω j) =ᵐ[μ]
      fun ω => (correctedField τ c hcm hint p : Ω → EuclideanSpace ℝ (Fin d)) ω j) :
    (∀ j, ∫ ω, c ω (0, j) * F ω j ∂μ = (effConductivity τ c hcm hint *ᵥ p) j) ∧
      p ⬝ᵥ (effConductivity τ c hcm hint *ᵥ p) = ∑ j, ∫ ω, c ω (0, j) * F ω j ^ 2 ∂μ := by
  refine ⟨fun j => ?_, ?_⟩
  · rw [effConductivity_mulVec_apply, real_inner_comm, inner_correctedField_eq,
      inner_correctedField_weighted τ hc hcm hint p hF]
  · rw [← inner_correctedField_self τ hc hcm hint p hF]
    calc p ⬝ᵥ (effConductivity τ c hcm hint *ᵥ p)
        = ∑ j, p j * inner ℝ (correctedField τ c hcm hint (Pi.single j 1))
            (correctedField τ c hcm hint p) := by
          simp only [dotProduct, effConductivity_mulVec_apply]
      _ = inner ℝ (∑ j, p j • correctedField τ c hcm hint (Pi.single j 1))
            (correctedField τ c hcm hint p) := by
          rw [sum_inner]
          simp only [real_inner_smul_left]
      _ = _ := by rw [← correctedField_eq_sum]

end LatticeHC

end
