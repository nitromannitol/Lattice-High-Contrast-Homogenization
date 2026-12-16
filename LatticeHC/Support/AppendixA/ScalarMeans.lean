import LatticeHC.Model
import LatticeHC.Support.AppendixA.AntitoneMeans
import LatticeHC.Support.AppendixA.CoarseDefs
import LatticeHC.Support.AppendixA.CoarseDuality
import LatticeHC.Support.AppendixA.CoarseEntryIntegrable
import LatticeHC.Support.AppendixA.CoarseFirstRecursion
import LatticeHC.Support.AppendixA.CoarseGeometricDecay
import LatticeHC.Support.AppendixA.CoarseLaw
import LatticeHC.Support.AppendixA.CoarseMeasurable
import LatticeHC.Support.AppendixA.CoarseMomentBounds
import LatticeHC.Support.AppendixA.CoarseMomentFacts
import LatticeHC.Support.AppendixA.CoarseMomentsLq
import LatticeHC.Support.AppendixA.CoarsePermute
import LatticeHC.Support.AppendixA.CoarseReflect
import LatticeHC.Support.AppendixA.CoarseRestrictMeasurable
import LatticeHC.Support.AppendixA.CoarseSandwichNorm
import LatticeHC.Support.AppendixA.CoarseScaling
import LatticeHC.Support.AppendixA.CoarseSideRate
import LatticeHC.Support.AppendixA.CoarseTranslate
import LatticeHC.Support.AppendixA.CoefficientUpper
import LatticeHC.Support.AppendixA.CoefficientUpperB
import LatticeHC.Support.AppendixA.CorrectorCurl
import LatticeHC.Support.AppendixA.CorrectorDiv
import LatticeHC.Support.AppendixA.CorrectorField
import LatticeHC.Support.AppendixA.CorrectorMean
import LatticeHC.Support.AppendixA.CorrectorPackage
import LatticeHC.Support.AppendixA.CubeTiling
import LatticeHC.Support.AppendixA.DiffusivityIdentification
import LatticeHC.Support.AppendixA.DirichletHarmonic
import LatticeHC.Support.AppendixA.EffectivePositive
import LatticeHC.Support.AppendixA.EffectiveUpper
import LatticeHC.Support.AppendixA.ExpectedCubeForms
import LatticeHC.Support.AppendixA.FaceWeight
import LatticeHC.Support.AppendixA.FiniteRangeTransfer
import LatticeHC.Support.AppendixA.HarmonicCoordinate
import LatticeHC.Support.AppendixA.HypMoments
import LatticeHC.Support.AppendixA.MeanProduct
import LatticeHC.Support.AppendixA.MeanTiles
import LatticeHC.Support.AppendixA.PartitionAverageA
import LatticeHC.Support.AppendixA.PartitionAverageB
import LatticeHC.Support.AppendixA.Sandwich
import LatticeHC.Support.AppendixA.UniverseReduction

/-!
# Scalar means of the coarse-grained matrices

For a positive field whose law is invariant under the translations, the coordinate permutations and
the reflections, with first moments of `c` and `c⁻¹` at most `M`, the expectations of `A_□` and
`B_□` on every cube of side `L ≥ 1` are `a(L) Id` and `b(L) Id` with `a(L), b(L) ∈ [M⁻¹, M]` and
`a(L) b(L) ≥ 1` (proof of `p:finite-range` (i)).
-/

universe u

open MeasureTheory ProbabilityTheory Filter Topology LatticeProb Matrix
open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- A function of the field has the same mean after a measurable map of the fields that preserves
the law of the field. -/
theorem integral_comp_eq_of_map_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Ω → Edge d → ℝ} (hcm : ∀ e, Measurable fun ω => c ω e)
    {t : (Edge d → ℝ) → (Edge d → ℝ)} (ht : Measurable t) (hlaw : (μ.map c).map t = μ.map c)
    {G : (Edge d → ℝ) → ℝ} (hG : Measurable G) :
    ∫ ω, G (t (c ω)) ∂μ = ∫ ω, G (c ω) ∂μ := by
  have hc : Measurable c := measurable_pi_iff.2 hcm
  calc ∫ ω, G (t (c ω)) ∂μ = ∫ x, G (t x) ∂(μ.map c) :=
        (integral_map hc.aemeasurable (hG.comp ht).aestronglyMeasurable).symm
    _ = ∫ y, G y ∂((μ.map c).map t) :=
        (integral_map ht.aemeasurable hG.aestronglyMeasurable).symm
    _ = ∫ y, G y ∂(μ.map c) := by rw [hlaw]
    _ = ∫ ω, G (c ω) ∂μ := integral_map hc.aemeasurable hG.aestronglyMeasurable

/-- The quadratic form of the entrywise mean of an integrable family of matrices is the mean of
the quadratic forms. -/
theorem dotProduct_integral_mulVec {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : Ω → Matrix (Fin d) (Fin d) ℝ} (hF : ∀ i j, Integrable (fun ω => F ω i j) μ)
    (p : Fin d → ℝ) :
    p ⬝ᵥ (Matrix.of (fun i j => ∫ ω, F ω i j ∂μ) *ᵥ p) = ∫ ω, p ⬝ᵥ (F ω *ᵥ p) ∂μ := by
  simp only [dotProduct, mulVec, Matrix.of_apply]
  rw [integral_finsetSum _ fun i _ => ?_]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, integral_finsetSum _ fun j _ => ?_]
    · simp only [integral_mul_const]
    · exact (hF i j).mul_const _
  · refine ((integrable_finsetSum _ fun j _ => ?_)).const_mul _
    exact (hF i j).mul_const _

/-- **Scalar mean of a symmetric covariant family of matrices.** Let `K z ξ` be a matrix depending
measurably on the field `ξ`, symmetric and integrable along the random field, covariant under the
translations, and whose quadratic form at the origin is covariant under the coordinate
permutations and, with the origin replaced by `zr k`, under the reflection in the coordinate `k`.
If the law of the field is stationary and point symmetric, the mean of `K z` is the same scalar
matrix for every `z`. -/
theorem exists_scalar_mean_of_symmetries {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Ω → Edge d → ℝ} (hcm : ∀ e, Measurable fun ω => c ω e)
    (hst : IsEdgeShiftStationary (μ.map c)) (hsym : IsPointSymmetric (μ.map c))
    (K : Site d → (Edge d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (zr : Fin d → Site d)
    (hKm : ∀ z i j, Measurable fun ξ => K z ξ i j)
    (hKi : ∀ z i j, Integrable (fun ω => K z (c ω) i j) μ)
    (hKs : ∀ z ω, (K z (c ω)).IsSymm)
    (hKshift : ∀ z ω, K z (c ω) = K 0 (shiftEdgeField z (c ω)))
    (hKperm : ∀ (σ : Equiv.Perm (Fin d)) (p : Fin d → ℝ) ω,
      p ⬝ᵥ (K 0 (fun e => c ω (permuteEdge σ e)) *ᵥ p) =
        (fun i => p (σ.symm i)) ⬝ᵥ (K 0 (c ω) *ᵥ fun i => p (σ.symm i)))
    (hKrefl : ∀ (k : Fin d) (p : Fin d → ℝ) ω,
      p ⬝ᵥ (K 0 (fun e => c ω (reflectEdge k e)) *ᵥ p) =
        (fun i => if i = k then -p i else p i) ⬝ᵥ
          (K (zr k) (c ω) *ᵥ fun i => if i = k then -p i else p i)) :
    ∃ s : ℝ, ∀ (z : Site d) (i j : Fin d),
      ∫ ω, K z (c ω) i j ∂μ = s * (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
  have hshiftint : ∀ z i j, ∫ ω, K z (c ω) i j ∂μ = ∫ ω, K 0 (c ω) i j ∂μ := fun z i j => by
    have hs : Measurable (shiftEdgeField (α := ℝ) z) :=
      measurable_pi_lambda _ fun e => measurable_pi_apply (z + e.1, e.2)
    calc ∫ ω, K z (c ω) i j ∂μ = ∫ ω, K 0 (shiftEdgeField z (c ω)) i j ∂μ := by
          simp only [hKshift z]
      _ = ∫ ω, K 0 (c ω) i j ∂μ := integral_comp_eq_of_map_eq hcm hs (hst z) (hKm 0 i j)
  set S : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => ∫ ω, K 0 (c ω) i j ∂μ with hS
  have hform : ∀ p, p ⬝ᵥ (S *ᵥ p) = ∫ ω, p ⬝ᵥ (K 0 (c ω) *ᵥ p) ∂μ := fun p =>
    dotProduct_integral_mulVec (hKi 0) p
  have hGm : ∀ p : Fin d → ℝ, Measurable fun ξ : Edge d → ℝ => p ⬝ᵥ (K 0 ξ *ᵥ p) := fun p => by
    simp only [dotProduct, mulVec]
    exact Finset.measurable_sum _ fun i _ => (Finset.measurable_sum _ fun j _ =>
      (hKm 0 i j).mul_const _).const_mul _
  have hSsymm : S.IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, hS, Matrix.of_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    have h := congrFun (congrFun (hKs 0 ω) j) i
    simp only [Matrix.transpose_apply] at h
    exact h.symm
  have hperm : ∀ (σ : Equiv.Perm (Fin d)) (p : Fin d → ℝ),
      (fun i => p (σ.symm i)) ⬝ᵥ (S *ᵥ fun i => p (σ.symm i)) = p ⬝ᵥ (S *ᵥ p) := fun σ p => by
    have ht : Measurable fun (ξ : Edge d → ℝ) (e : Edge d) => ξ (permuteEdge σ e) :=
      measurable_pi_lambda _ fun e => measurable_pi_apply (permuteEdge σ e)
    rw [hform, hform]
    calc ∫ ω, (fun i => p (σ.symm i)) ⬝ᵥ (K 0 (c ω) *ᵥ fun i => p (σ.symm i)) ∂μ
        = ∫ ω, p ⬝ᵥ (K 0 (fun e => c ω (permuteEdge σ e)) *ᵥ p) ∂μ :=
          integral_congr_ae (Filter.Eventually.of_forall fun ω => (hKperm σ p ω).symm)
      _ = ∫ ω, p ⬝ᵥ (K 0 (c ω) *ᵥ p) ∂μ :=
          integral_comp_eq_of_map_eq hcm ht (hsym.1 σ) (hGm p)
  have hrefl : ∀ (k : Fin d) (p : Fin d → ℝ),
      (fun i => if i = k then -p i else p i) ⬝ᵥ (S *ᵥ fun i => if i = k then -p i else p i) =
        p ⬝ᵥ (S *ᵥ p) := fun k p => by
    have ht : Measurable fun (ξ : Edge d → ℝ) (e : Edge d) => ξ (reflectEdge k e) :=
      measurable_pi_lambda _ fun e => measurable_pi_apply (reflectEdge k e)
    have hS' : Matrix.of (fun i j => ∫ ω, K (zr k) (c ω) i j ∂μ) = S := by
      ext i j
      exact hshiftint (zr k) i j
    have hform' : (fun i => if i = k then -p i else p i) ⬝ᵥ
        (S *ᵥ fun i => if i = k then -p i else p i) = ∫ ω, (fun i => if i = k then -p i else p i) ⬝ᵥ
          (K (zr k) (c ω) *ᵥ fun i => if i = k then -p i else p i) ∂μ := by
      rw [← hS']
      exact dotProduct_integral_mulVec (hKi (zr k)) _
    rw [hform', hform]
    calc _ = ∫ ω, p ⬝ᵥ (K 0 (fun e => c ω (reflectEdge k e)) *ᵥ p) ∂μ :=
          integral_congr_ae (Filter.Eventually.of_forall fun ω => (hKrefl k p ω).symm)
      _ = ∫ ω, p ⬝ᵥ (K 0 (c ω) *ᵥ p) ∂μ :=
          integral_comp_eq_of_map_eq hcm ht (hsym.2 k) (hGm p)
  obtain ⟨s, hs⟩ := eq_smul_one_of_signed_perm_invariant hSsymm hperm hrefl
  refine ⟨s, fun z i j => ?_⟩
  rw [hshiftint z i j]
  have := congrFun (congrFun hs i) j
  simpa [hS] using this

/-- **The mean of `A_{z+□}` is the same scalar matrix for every cube.** Route: apply
`exists_scalar_mean_of_symmetries` to `A_□` as a function of the field, using the translation
covariance `coarseA_translate` and the covariance under permutations `coarseA_form_permute` and
reflections `coarseA_form_reflect`. -/
theorem exists_scalar_mean_coarseA {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M : ℝ} {c : Ω → Edge d → ℝ} (hc : ∀ ω e, 0 < c ω e)
    (hcm : ∀ e, Measurable fun ω => c ω e) (hst : IsEdgeShiftStationary (μ.map c))
    (hsym : IsPointSymmetric (μ.map c)) (hmom : MomentBound μ c M 1) {L : ℕ} :
    ∃ s : ℝ, ∀ (z : Site d) (i j : Fin d),
      ∫ ω, coarseA (c ω) z L (fun e _ => hc ω e) i j ∂μ =
        s * (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
  have hK : ∀ (z : Site d) (ξ : Edge d → ℝ) (hξ : ∀ e, 0 < ξ e),
      coarseAR z L (fun e : edgesOf z L => ξ e.1) = coarseA ξ z L (fun e _ => hξ e) :=
    fun z ξ hξ => (coarseA_eq_coarseAR ξ hξ z L).symm
  have hmain := exists_scalar_mean_of_symmetries hcm hst hsym
    (fun z ξ => coarseAR z L (fun e : edgesOf z L => ξ e.1))
    (fun k i => if i = k then -(L : ℤ) else 0)
    (fun z i j => (measurable_coarseAR z L i j).comp
      (measurable_pi_lambda _ fun e => measurable_pi_apply e.1))
    (fun z i j => by
      have h := (integrable_coarse_entry (L := L) hc hcm hmom z i j).1
      simpa only [coarseA_eq_coarseAR] using h)
    (fun z ω => by
      simp only [hK z (c ω) (hc ω)]
      exact (coarseA_spec (c ω) z L _).1)
    (fun z ω => by
      simp only [hK z (c ω) (hc ω), hK 0 (shiftEdgeField z (c ω)) (fun e => hc ω _)]
      exact coarseA_translate (c ω) (hc ω) z L)
    (fun σ p ω => by
      simp only [hK 0 (c ω) (hc ω), hK 0 (fun e => c ω (permuteEdge σ e)) (fun e => hc ω _)]
      exact coarseA_form_permute σ (c ω) (hc ω) L p)
    (fun k p ω => by
      simp only [hK (fun i => if i = k then -(L : ℤ) else 0) (c ω) (hc ω),
        hK 0 (fun e => c ω (reflectEdge k e)) (fun e => hc ω _)]
      exact coarseA_form_reflect k (c ω) (hc ω) L p)
  obtain ⟨s, hs⟩ := hmain
  refine ⟨s, fun z i j => ?_⟩
  rw [← hs z i j]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by
    simp only [hK z (c ω) (hc ω)])

/-- **The mean of `B_{z+□}` is the same scalar matrix for every cube.** Route: apply
`exists_scalar_mean_of_symmetries` to `B_□` as a function of the field, using the translation
covariance `coarseB_translate` and the covariance under permutations `coarseB_form_permute` and
reflections `coarseB_form_reflect`. -/
theorem exists_scalar_mean_coarseB {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M : ℝ} {c : Ω → Edge d → ℝ} (hc : ∀ ω e, 0 < c ω e)
    (hcm : ∀ e, Measurable fun ω => c ω e) (hst : IsEdgeShiftStationary (μ.map c))
    (hsym : IsPointSymmetric (μ.map c)) (hmom : MomentBound μ c M 1) {L : ℕ} :
    ∃ s : ℝ, ∀ (z : Site d) (i j : Fin d),
      ∫ ω, coarseB (c ω) z L (fun e _ => hc ω e) i j ∂μ =
        s * (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
  have hK : ∀ (z : Site d) (ξ : Edge d → ℝ) (hξ : ∀ e, 0 < ξ e),
      coarseBR z L (fun e : edgesOf z L => ξ e.1) = coarseB ξ z L (fun e _ => hξ e) :=
    fun z ξ hξ => (coarseB_eq_coarseBR ξ hξ z L).symm
  have hmain := exists_scalar_mean_of_symmetries hcm hst hsym
    (fun z ξ => coarseBR z L (fun e : edgesOf z L => ξ e.1))
    (fun k i => if i = k then -(L : ℤ) else 0)
    (fun z i j => (measurable_coarseBR z L i j).comp
      (measurable_pi_lambda _ fun e => measurable_pi_apply e.1))
    (fun z i j => by
      have h := (integrable_coarse_entry (L := L) hc hcm hmom z i j).2
      simpa only [coarseB_eq_coarseBR] using h)
    (fun z ω => by
      simp only [hK z (c ω) (hc ω)]
      exact (coarseB_spec (c ω) z L _).1)
    (fun z ω => by
      simp only [hK z (c ω) (hc ω), hK 0 (shiftEdgeField z (c ω)) (fun e => hc ω _)]
      exact coarseB_translate (c ω) (hc ω) z L)
    (fun σ p ω => by
      simp only [hK 0 (c ω) (hc ω), hK 0 (fun e => c ω (permuteEdge σ e)) (fun e => hc ω _)]
      exact coarseB_form_permute σ (c ω) (hc ω) L p)
    (fun k p ω => by
      simp only [hK (fun i => if i = k then -(L : ℤ) else 0) (c ω) (hc ω),
        hK 0 (fun e => c ω (reflectEdge k e)) (fun e => hc ω _)]
      exact coarseB_form_reflect k (c ω) (hc ω) L p)
  obtain ⟨s, hs⟩ := hmain
  refine ⟨s, fun z i j => ?_⟩
  rw [← hs z i j]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by
    simp only [hK z (c ω) (hc ω)])

/-- A function dominated by the face-weighted average `L^{-d} Σ_{e ∥ e_j} w_□(e) g_e` of fields
with means at most `M` has mean at most `M` (`Σ_{e ∥ e_j} w_□(e) = L^d`). -/
theorem integral_le_of_weighted_edge_sum_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M : ℝ} {g : Ω → Edge d → ℝ} (hgi : ∀ e, Integrable (fun ω => g ω e) μ)
    (hgM : ∀ e, ∫ ω, g ω e ∂μ ≤ M) (z : Site d) {L : ℕ} (hL : 1 ≤ L) (j : Fin d)
    {F : Ω → ℝ} (hFi : Integrable F μ)
    (hle : ∀ ω, F ω ≤ ((L : ℝ) ^ d)⁻¹ *
      ∑ e ∈ (edgesOf z L).filter (fun e => e.2 = j), faceWeight z L e * g ω e) :
    ∫ ω, F ω ∂μ ≤ M := by
  have hw : ∀ e, 0 ≤ faceWeight z L e := fun e => by unfold faceWeight; positivity
  have hsumi : ∀ e ∈ (edgesOf z L).filter (fun e => e.2 = j),
      Integrable (fun ω => faceWeight z L e * g ω e) μ := fun e _ => (hgi e).const_mul _
  have hRi : Integrable (fun ω => ((L : ℝ) ^ d)⁻¹ *
      ∑ e ∈ (edgesOf z L).filter (fun e => e.2 = j), faceWeight z L e * g ω e) μ :=
    (integrable_finsetSum _ hsumi).const_mul _
  calc ∫ ω, F ω ∂μ ≤ ∫ ω, ((L : ℝ) ^ d)⁻¹ *
        ∑ e ∈ (edgesOf z L).filter (fun e => e.2 = j), faceWeight z L e * g ω e ∂μ :=
        integral_mono hFi hRi hle
    _ = ((L : ℝ) ^ d)⁻¹ *
        ∑ e ∈ (edgesOf z L).filter (fun e => e.2 = j), faceWeight z L e * ∫ ω, g ω e ∂μ := by
        rw [integral_const_mul, integral_finsetSum _ hsumi]
        simp only [integral_const_mul]
    _ ≤ ((L : ℝ) ^ d)⁻¹ *
        ∑ e ∈ (edgesOf z L).filter (fun e => e.2 = j), faceWeight z L e * M := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => ?_)
          (inv_nonneg.2 (pow_nonneg (Nat.cast_nonneg L) d))
        exact mul_le_mul_of_nonneg_left (hgM e) (hw e)
    _ = M := by
        rw [← Finset.sum_mul, sum_faceWeight_eq z hL j]
        have : ((L : ℝ) ^ d) ≠ 0 := pow_ne_zero _ (by positivity)
        field_simp

/-- The diagonal entry of `A_□` is at most the face-weighted average of the conductances. -/
theorem coarseA_diag_le (c : Edge d → ℝ) (z : Site d) (L : ℕ)
    (hc : ∀ e ∈ edgesOf z L, 0 < c e) (i : Fin d) :
    coarseA c z L hc i i ≤ ((L : ℝ) ^ d)⁻¹ *
      ∑ e ∈ (edgesOf z L).filter (fun e => e.2 = i), faceWeight z L e * c e := by
  classical
  have h := dotProduct_coarseA_le c z L hc (Pi.single i 1)
  simpa [Pi.single_apply] using h

/-- The diagonal entry of `B_□` is at most the face-weighted average of the resistances. -/
theorem coarseB_diag_le (c : Edge d → ℝ) (z : Site d) (L : ℕ)
    (hc : ∀ e ∈ edgesOf z L, 0 < c e) (i : Fin d) :
    coarseB c z L hc i i ≤ ((L : ℝ) ^ d)⁻¹ *
      ∑ e ∈ (edgesOf z L).filter (fun e => e.2 = i), faceWeight z L e * (c e)⁻¹ := by
  classical
  have h := dotProduct_coarseB_le c z L hc (Pi.single i 1)
  simpa [Pi.single_apply] using h

/-- The diagonal entries of `B_□` are positive. -/
theorem coarseB_diag_pos (c : Edge d → ℝ) (z : Site d) {L : ℕ} (hL : 1 ≤ L)
    (hc : ∀ e ∈ edgesOf z L, 0 < c e) (i : Fin d) : 0 < coarseB c z L hc i i := by
  classical
  have h := coarseB_form_pos c z hL hc (q := Pi.single i 1) fun h => by
    have := congrFun h i
    simp at this
  simpa using h

/-- **Scalar means.** For a positive field whose law is stationary under the translations and
invariant under the coordinate permutations and reflections (`IsPointSymmetric`), with
`E c_e ≤ M` and `E c_e⁻¹ ≤ M`: there are `a(L), b(L) ∈ [M⁻¹, M]` with `E A_□ = a(L) Id`,
`E B_□ = b(L) Id` for **every** cube of side `L ≥ 1`, and `a(L) b(L) ≥ 1`. Route:
(1) `E A_{z+□} = E A_□` by `lintegral_coarse_shift` (or `coarseA_translate` and `integral_map`);
(2) for `Ā = E A_□` (entries integrable by `integrable_coarse_entry`), the form `p·Āp` is
invariant under `p ↦ p ∘ σ⁻¹` and under the sign change of one coordinate: integrate
`coarseA_form_permute` and `coarseA_form_reflect` and use that the law of `c` is invariant
(`integral_map` for `fun ξ e => ξ (permuteEdge σ e)`, `fun ξ e => ξ (reflectEdge k e)`, with the
entries of `coarseAR` measurable by `measurable_coarseAR`) and (1) for the translate `z'`; (3) `Ā`
is scalar; same for `B`; (4) the upper bounds: `a ≤ E Λ ≤ M` (`dotProduct_coarseA_le`,
`sum_faceWeight_eq`), `b ≤ M`; (5) `b > 0` by `coarseB_form_pos` and
`integral_pos_iff_support_of_nonneg`; (6) `a b ≥ 1` is `one_le_mul_of_coarse_means`; then
`a ≥ 1/b ≥ 1/M`, `b ≥ 1/a ≥ 1/M`. -/
theorem exists_coarse_means (hd : 1 ≤ d) {M : ℝ} (hM : 0 < M) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {c : Ω → Edge d → ℝ} (hc : ∀ ω e, 0 < c ω e)
    (hcm : ∀ e, Measurable fun ω => c ω e) (hst : IsEdgeShiftStationary (μ.map c))
    (hsym : IsPointSymmetric (μ.map c)) (hmom : MomentBound μ c M 1) :
    ∃ a b : ℕ → ℝ, CubeMeans μ c hc a b ∧ ∀ L : ℕ, 1 ≤ L →
      M⁻¹ ≤ a L ∧ a L ≤ M ∧ M⁻¹ ≤ b L ∧ b L ≤ M ∧ 1 ≤ a L * b L := by
  classical
  let i₀ : Fin d := ⟨0, hd⟩
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ, ∀ L, a L =
      ∫ ω, coarseA (c ω) 0 L (fun e _ => hc ω e) i₀ i₀ ∂μ := ⟨_, fun _ => rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ → ℝ, ∀ L, b L =
      ∫ ω, coarseB (c ω) 0 L (fun e _ => hc ω e) i₀ i₀ ∂μ := ⟨_, fun _ => rfl⟩
  have hAmean : ∀ L : ℕ, ∀ (z : Site d) (i j : Fin d),
      ∫ ω, coarseA (c ω) z L (fun e _ => hc ω e) i j ∂μ =
        a L * (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
    intro L z i j
    obtain ⟨s, hs⟩ := exists_scalar_mean_coarseA (L := L) hc hcm hst hsym hmom
    have h0 := hs 0 i₀ i₀
    rw [Matrix.one_apply_eq, mul_one] at h0
    rw [hs z i j, ha L, h0]
  have hBmean : ∀ L : ℕ, ∀ (z : Site d) (i j : Fin d),
      ∫ ω, coarseB (c ω) z L (fun e _ => hc ω e) i j ∂μ =
        b L * (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
    intro L z i j
    obtain ⟨s, hs⟩ := exists_scalar_mean_coarseB (L := L) hc hcm hst hsym hmom
    have h0 := hs 0 i₀ i₀
    rw [Matrix.one_apply_eq, mul_one] at h0
    rw [hs z i j, hb L, h0]
  refine ⟨a, b, fun z L _ i j => ⟨hAmean L z i j, hBmean L z i j⟩, fun L hL => ?_⟩
  have hAi : ∀ i j, Integrable (fun ω => coarseA (c ω) 0 L (fun e _ => hc ω e) i j) μ :=
    fun i j => (integrable_coarse_entry hc hcm hmom 0 i j).1
  have hBi : ∀ i j, Integrable (fun ω => coarseB (c ω) 0 L (fun e _ => hc ω e) i j) μ :=
    fun i j => (integrable_coarse_entry hc hcm hmom 0 i j).2
  have haM : a L ≤ M := by
    rw [ha L]
    exact integral_le_of_weighted_edge_sum_le (g := c)
      (fun e => (integrable_of_momentBound hc hcm hmom e).1)
      (fun e => (integrable_of_momentBound hc hcm hmom e).2.2.1) 0 hL i₀ (hAi i₀ i₀)
      fun ω => coarseA_diag_le (c ω) 0 L (fun e _ => hc ω e) i₀
  have hbM : b L ≤ M := by
    rw [hb L]
    exact integral_le_of_weighted_edge_sum_le (g := fun ω e => (c ω e)⁻¹)
      (fun e => (integrable_of_momentBound hc hcm hmom e).2.1)
      (fun e => (integrable_of_momentBound hc hcm hmom e).2.2.2) 0 hL i₀ (hBi i₀ i₀)
      fun ω => coarseB_diag_le (c ω) 0 L (fun e _ => hc ω e) i₀
  have hbpos : 0 < b L := by
    rw [hb L, integral_pos_iff_support_of_nonneg (fun ω => ?_) (hBi i₀ i₀)]
    · have hsupp : Function.support
          (fun ω => coarseB (c ω) 0 L (fun e _ => hc ω e) i₀ i₀) = Set.univ := by
        ext ω
        simp only [Function.mem_support, Set.mem_univ, iff_true]
        exact (coarseB_diag_pos (c ω) 0 hL (fun e _ => hc ω e) i₀).ne'
      rw [hsupp]
      simp
    · exact (coarseB_diag_pos (c ω) 0 hL (fun e _ => hc ω e) i₀).le
  have hab : 1 ≤ a L * b L :=
    one_le_mul_of_coarse_means hd c hc 0 hL (a L) (b L) hbpos hAi hBi (hAmean L 0)
      (hBmean L 0)
  have hMa : M⁻¹ ≤ a L := by
    have h1 : M⁻¹ ≤ (b L)⁻¹ := inv_anti₀ hbpos hbM
    have h2 : (b L)⁻¹ ≤ a L := by
      rw [inv_eq_one_div, div_le_iff₀ hbpos]
      exact hab
    exact h1.trans h2
  have hapos : 0 < a L := lt_of_lt_of_le (inv_pos.2 hM) hMa
  have hMb : M⁻¹ ≤ b L := by
    have h1 : M⁻¹ ≤ (a L)⁻¹ := inv_anti₀ hapos haM
    have h2 : (a L)⁻¹ ≤ b L := by
      rw [inv_eq_one_div, div_le_iff₀ hapos, mul_comm]
      exact hab
    exact h1.trans h2
  exact ⟨hMa, haM, hMb, hbM, hab⟩

end LatticeHC

end
