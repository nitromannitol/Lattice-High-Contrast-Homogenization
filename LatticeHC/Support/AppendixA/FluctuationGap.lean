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
import LatticeHC.Support.AppendixA.DeviationBound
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
import LatticeHC.Support.AppendixA.ScalarMeans
import LatticeHC.Support.AppendixA.UniverseReduction

/-!
# Fluctuations of the coarse-grained matrices by the square root of the gap

`E‖A_□ − b(L)⁻¹‖` and `E‖B_□ − a(L)⁻¹‖` are at most `d M² (a(L) − b(L)⁻¹)^{1/2}` (proof of
`p:coarse`): testing the duality `2p·q ≤ p·A p + q·B q` gives `|(A − w)x|² ≤ ‖A‖ x·(A − 2w + w²B)x`
without inverting `A`; summing over a basis and Cauchy–Schwarz in `ω` conclude.
-/

universe u

open MeasureTheory ProbabilityTheory Filter Topology LatticeProb Matrix
open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- **The quadratic form of `(A - w) A⁻¹ (A - w)`, without inverting `A`.** If `A` is symmetric and
`2 p · q ≤ p · A p + q · B q` for all `p`, `q` (so `A⁻¹ ⪯ B`), then
`|(A - w) x|² ≤ ‖A‖ · x · (A - 2w + w² B) x`. Test the duality with `p = x - t (A - w) x` and
`q = w x`, then optimize in `t`. -/
theorem dotProduct_sub_smul_one_mulVec_self_le {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsSymm)
    (hAB : ∀ p q : Fin d → ℝ, 2 * (p ⬝ᵥ q) ≤ p ⬝ᵥ (A *ᵥ p) + q ⬝ᵥ (B *ᵥ q)) (w : ℝ)
    (x : Fin d → ℝ) :
    ((A - w • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ x) ⬝ᵥ
        ((A - w • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ x) ≤
      ‖A‖ * (x ⬝ᵥ (A *ᵥ x) - 2 * w * (x ⬝ᵥ x) + w ^ 2 * (x ⬝ᵥ (B *ᵥ x))) := by
  obtain ⟨z, hz⟩ : ∃ z : Fin d → ℝ, z = A *ᵥ x - w • x := ⟨_, rfl⟩
  have hZx : (A - w • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ x = z := by
    rw [hz, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [hZx]
  have hsymm : ∀ u v : Fin d → ℝ, u ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ u) := by
    intro u v
    have : u ⬝ᵥ (A *ᵥ v) = (A *ᵥ u) ⬝ᵥ v := by
      rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hA.eq]
    rw [this, dotProduct_comm]
  have hm : z ⬝ᵥ z = z ⬝ᵥ (A *ᵥ x) - w * (z ⬝ᵥ x) := by
    have : z ⬝ᵥ z = z ⬝ᵥ (A *ᵥ x - w • x) := by rw [← hz]
    rw [this, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have hzAz : z ⬝ᵥ (A *ᵥ z) ≤ ‖A‖ * (z ⬝ᵥ z) :=
    (le_abs_self _).trans (abs_dotProduct_mulVec_le_opNorm A z)
  set r := x ⬝ᵥ (A *ᵥ x) - 2 * w * (x ⬝ᵥ x) + w ^ 2 * (x ⬝ᵥ (B *ᵥ x)) with hr
  have key : ∀ t : ℝ, 2 * t * (z ⬝ᵥ z) - t ^ 2 * ‖A‖ * (z ⬝ᵥ z) ≤ r := by
    intro t
    have h := hAB (x - t • z) (w • x)
    simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul] at h
    have h1 : t * (x ⬝ᵥ (A *ᵥ z)) = t * (z ⬝ᵥ (A *ᵥ x)) := by rw [hsymm x z]
    have h2 : t ^ 2 * (z ⬝ᵥ (A *ᵥ z)) ≤ t ^ 2 * (‖A‖ * (z ⬝ᵥ z)) :=
      mul_le_mul_of_nonneg_left hzAz (sq_nonneg t)
    have hm' : t * (z ⬝ᵥ z) = t * (z ⬝ᵥ (A *ᵥ x)) - t * w * (z ⬝ᵥ x) := by
      rw [hm]; ring
    rw [hr]
    nlinarith
  have hm0 : 0 ≤ z ⬝ᵥ z := dotProduct_self_star_nonneg z
  have hα : 0 ≤ ‖A‖ := norm_nonneg _
  have hr0 : 0 ≤ r := by simpa using key 0
  rcases hα.lt_or_eq with hα' | hα'
  · have h := key ‖A‖⁻¹
    have h3 : ‖A‖ * (2 * ‖A‖⁻¹ * (z ⬝ᵥ z) - ‖A‖⁻¹ ^ 2 * ‖A‖ * (z ⬝ᵥ z)) = z ⬝ᵥ z := by
      field_simp
      ring
    calc z ⬝ᵥ z = ‖A‖ * (2 * ‖A‖⁻¹ * (z ⬝ᵥ z) - ‖A‖⁻¹ ^ 2 * ‖A‖ * (z ⬝ᵥ z)) := h3.symm
      _ ≤ ‖A‖ * r := mul_le_mul_of_nonneg_left h hα
  · rw [← hα']
    by_contra hcon
    have hmpos : 0 < z ⬝ᵥ z := by
      by_contra hn
      apply hcon
      have : z ⬝ᵥ z = 0 := le_antisymm (not_lt.1 hn) hm0
      rw [this]
      simp
    have h := key ((r + 1) / (2 * (z ⬝ᵥ z)))
    rw [← hα'] at h
    have h4 : 2 * ((r + 1) / (2 * (z ⬝ᵥ z))) * (z ⬝ᵥ z) = r + 1 := by
      field_simp
    simp only [mul_zero, zero_mul, sub_zero] at h
    rw [h4] at h
    linarith

/-- The squared Euclidean norm of the image of `p` is at most the sum of the squares of the entries
times `|p|²` (Cauchy–Schwarz in each row). -/
theorem dotProduct_mulVec_self_le_sum_sq (Z : Matrix (Fin d) (Fin d) ℝ) (p : Fin d → ℝ) :
    (Z *ᵥ p) ⬝ᵥ (Z *ᵥ p) ≤ (∑ k, ∑ i, Z k i ^ 2) * (p ⬝ᵥ p) := by
  have h : ∀ k, (Z *ᵥ p) k ^ 2 ≤ (∑ i, Z k i ^ 2) * (p ⬝ᵥ p) := fun k => by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => Z k i) p
    simpa [Matrix.mulVec, dotProduct, sq] using this
  calc (Z *ᵥ p) ⬝ᵥ (Z *ᵥ p) = ∑ k, (Z *ᵥ p) k ^ 2 := by simp [dotProduct, sq]
    _ ≤ ∑ k, (∑ i, Z k i ^ 2) * (p ⬝ᵥ p) := Finset.sum_le_sum fun k _ => h k
    _ = (∑ k, ∑ i, Z k i ^ 2) * (p ⬝ᵥ p) := by rw [Finset.sum_mul]

/-- **The operator norm of a symmetric matrix is at most the root of the sum of the squares of its
entries** (the Frobenius bound). -/
theorem opNorm_le_sqrt_of_sum_sq_le {Z : Matrix (Fin d) (Fin d) ℝ} (hZ : Z.IsSymm) {C : ℝ}
    (h : ∑ k, ∑ i, Z k i ^ 2 ≤ C) : ‖Z‖ ≤ Real.sqrt C := by
  refine opNorm_le_of_abs_dotProduct_le hZ (Real.sqrt_nonneg _) fun p => ?_
  have hP : 0 ≤ p ⬝ᵥ p := dotProduct_self_star_nonneg p
  have h1 : (p ⬝ᵥ (Z *ᵥ p)) ^ 2 ≤ (p ⬝ᵥ p) * ((Z *ᵥ p) ⬝ᵥ (Z *ᵥ p)) := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ p (Z *ᵥ p)
    simpa [dotProduct, sq] using this
  have h2 : (Z *ᵥ p) ⬝ᵥ (Z *ᵥ p) ≤ C * (p ⬝ᵥ p) :=
    (dotProduct_mulVec_self_le_sum_sq Z p).trans (mul_le_mul_of_nonneg_right h hP)
  have hC : 0 ≤ C := (Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun i _ => sq_nonneg _).trans h
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) hP)
  calc (p ⬝ᵥ (Z *ᵥ p)) ^ 2 ≤ (p ⬝ᵥ p) * (C * (p ⬝ᵥ p)) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 hP)
    _ = (Real.sqrt C * (p ⬝ᵥ p)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hC]; ring

/-- **The diagonal of `A - 2w + w² B` has a nonnegative sum.** Test the duality with `p = e_i`,
`q = w e_i`. -/
theorem sum_diag_nonneg_of_duality {A B : Matrix (Fin d) (Fin d) ℝ}
    (hAB : ∀ p q : Fin d → ℝ, 2 * (p ⬝ᵥ q) ≤ p ⬝ᵥ (A *ᵥ p) + q ⬝ᵥ (B *ᵥ q)) (w : ℝ) :
    0 ≤ ∑ i, (A i i - 2 * w + w ^ 2 * B i i) := by
  classical
  refine Finset.sum_nonneg fun i _ => ?_
  have h := hAB (Pi.single i 1) (w • Pi.single i 1)
  simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at h
  simp at h
  nlinarith

/-- **`‖A - w‖² ≤ ‖A‖ tr(A - 2w + w² B)` under the duality `A⁻¹ ⪯ B`.** -/
theorem norm_sub_smul_one_le_sqrt {A B : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm)
    (hAB : ∀ p q : Fin d → ℝ, 2 * (p ⬝ᵥ q) ≤ p ⬝ᵥ (A *ᵥ p) + q ⬝ᵥ (B *ᵥ q)) (w : ℝ) :
    ‖A - w • (1 : Matrix (Fin d) (Fin d) ℝ)‖ ≤
      Real.sqrt (‖A‖ * ∑ i, (A i i - 2 * w + w ^ 2 * B i i)) := by
  classical
  refine opNorm_le_sqrt_of_sum_sq_le (hA.sub ?_) ?_
  · exact (Matrix.isSymm_one.smul w)
  · have hcol : ∀ i, ∑ k, (A - w • (1 : Matrix (Fin d) (Fin d) ℝ)) k i ^ 2 ≤
        ‖A‖ * (A i i - 2 * w + w ^ 2 * B i i) := fun i => by
      have h := dotProduct_sub_smul_one_mulVec_self_le hA hAB w (Pi.single i 1)
      have e0 : ((A - w • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ Pi.single i 1) ⬝ᵥ
          ((A - w • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ Pi.single i 1) =
          ∑ k, (A - w • (1 : Matrix (Fin d) (Fin d) ℝ)) k i ^ 2 := by
        simp [dotProduct, sq]
      have e1 : (Pi.single i 1 : Fin d → ℝ) ⬝ᵥ (A *ᵥ Pi.single i 1) = A i i := by simp
      have e2 : (Pi.single i 1 : Fin d → ℝ) ⬝ᵥ (Pi.single i 1) = 1 := by simp
      have e3 : (Pi.single i 1 : Fin d → ℝ) ⬝ᵥ (B *ᵥ Pi.single i 1) = B i i := by simp
      rwa [e0, e1, e2, e3, mul_one] at h
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hcol i

/-- **`E‖X - w‖ ≤ (E‖X‖ · E tr(X - 2w + w² Y))^{1/2}` for a random matrix `X` and `Y` satisfying
the duality pointwise** (Cauchy–Schwarz in `ω` applied to
`‖X - w‖ ≤ (‖X‖ tr(X - 2w + w² Y))^{1/2}`), with `‖X‖` replaced by a measurable majorant `Λ` of mean
at most `K`. -/
theorem lintegral_enorm_sub_smul_one_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → Matrix (Fin d) (Fin d) ℝ} (hX : ∀ ω, (X ω).IsSymm)
    (hXY : ∀ ω (p q : Fin d → ℝ), 2 * (p ⬝ᵥ q) ≤ p ⬝ᵥ (X ω *ᵥ p) + q ⬝ᵥ (Y ω *ᵥ q))
    {Λ : Ω → ℝ} (hΛm : Measurable Λ) (hΛ : ∀ ω, ‖X ω‖ ≤ Λ ω) {K : ℝ} (hK0 : 0 ≤ K)
    (hΛK : ∫⁻ ω, ENNReal.ofReal (Λ ω) ∂μ ≤ ENNReal.ofReal K)
    (hXi : ∀ i, Integrable (fun ω => X ω i i) μ) (hYi : ∀ i, Integrable (fun ω => Y ω i i) μ)
    (w : ℝ) :
    ∫⁻ ω, ‖X ω - w • (1 : Matrix (Fin d) (Fin d) ℝ)‖ₑ ∂μ ≤
      ENNReal.ofReal (Real.sqrt
        (K * ∑ i, (∫ ω, X ω i i ∂μ - 2 * w + w ^ 2 * ∫ ω, Y ω i i ∂μ))) := by
  set τ : Ω → ℝ := fun ω => ∑ i, (X ω i i - 2 * w + w ^ 2 * Y ω i i) with hτ
  have hτ0 : ∀ ω, 0 ≤ τ ω := fun ω => sum_diag_nonneg_of_duality (hXY ω) w
  have hterm : ∀ i, Integrable (fun ω => X ω i i - 2 * w + w ^ 2 * Y ω i i) μ := fun i =>
    ((hXi i).sub (integrable_const _)).add ((hYi i).const_mul _)
  have hτi : Integrable τ μ := integrable_finsetSum _ fun i _ => hterm i
  have hτint : ∫ ω, τ ω ∂μ = ∑ i, (∫ ω, X ω i i ∂μ - 2 * w + w ^ 2 * ∫ ω, Y ω i i ∂μ) := by
    rw [hτ]
    refine (integral_finsetSum (f := fun i ω => X ω i i - 2 * w + w ^ 2 * Y ω i i)
      Finset.univ fun i _ => hterm i).trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    have e1 := integral_sub (μ := μ) (hXi i) (integrable_const (2 * w))
    have e2 := integral_add (μ := μ) ((hXi i).sub (integrable_const (2 * w)))
      ((hYi i).const_mul (w ^ 2))
    have e3 := integral_const_mul (μ := μ) (w ^ 2) fun ω => Y ω i i
    simp only [integral_const, probReal_univ, one_smul] at e1
    simp only [Pi.sub_apply] at e2
    rw [e2, e3, e1]
  have hT0 : 0 ≤ ∫ ω, τ ω ∂μ := integral_nonneg hτ0
  have hΛ0 : ∀ ω, 0 ≤ Λ ω := fun ω => (norm_nonneg _).trans (hΛ ω)
  have hpt : ∀ ω, ‖X ω - w • (1 : Matrix (Fin d) (Fin d) ℝ)‖ₑ ≤
      ENNReal.ofReal (Real.sqrt (Λ ω)) * ENNReal.ofReal (Real.sqrt (τ ω)) := fun ω => by
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Real.sqrt_mul (hΛ0 ω)]
    exact (norm_sub_smul_one_le_sqrt (hX ω) (hXY ω) w).trans
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (hΛ ω) (hτ0 ω)))
  have hf : AEMeasurable (fun ω => ENNReal.ofReal (Real.sqrt (Λ ω))) μ :=
    (ENNReal.measurable_ofReal.comp hΛm.sqrt).aemeasurable
  have hg : AEMeasurable (fun ω => ENNReal.ofReal (Real.sqrt (τ ω))) μ :=
    (ENNReal.measurable_ofReal.comp_aemeasurable
      (hτi.aestronglyMeasurable.aemeasurable.sqrt))
  have hsq : ∀ y : ℝ, 0 ≤ y → ENNReal.ofReal (Real.sqrt y) ^ (2 : ℝ) = ENNReal.ofReal y :=
    fun y hy => by
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) zero_le_two, Real.rpow_two,
        Real.sq_sqrt hy]
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf hg
  have h1 : ∫⁻ ω, ENNReal.ofReal (Real.sqrt (Λ ω)) ^ (2 : ℝ) ∂μ =
      ∫⁻ ω, ENNReal.ofReal (Λ ω) ∂μ :=
    lintegral_congr fun ω => hsq _ (hΛ0 ω)
  have h2 : ∫⁻ ω, ENNReal.ofReal (Real.sqrt (τ ω)) ^ (2 : ℝ) ∂μ =
      ENNReal.ofReal (∫ ω, τ ω ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hτi (Filter.Eventually.of_forall hτ0)]
    exact lintegral_congr fun ω => hsq _ (hτ0 ω)
  calc ∫⁻ ω, ‖X ω - w • (1 : Matrix (Fin d) (Fin d) ℝ)‖ₑ ∂μ
      ≤ ∫⁻ ω, (fun ω => ENNReal.ofReal (Real.sqrt (Λ ω))) ω *
          (fun ω => ENNReal.ofReal (Real.sqrt (τ ω))) ω ∂μ := lintegral_mono hpt
    _ ≤ _ := hH
    _ ≤ ENNReal.ofReal K ^ (1 / (2 : ℝ)) * ENNReal.ofReal (∫ ω, τ ω ∂μ) ^ (1 / (2 : ℝ)) := by
        rw [h1, h2]
        gcongr
    _ = _ := by
        rw [ENNReal.ofReal_rpow_of_nonneg hK0 (by norm_num),
          ENNReal.ofReal_rpow_of_nonneg hT0 (by norm_num), ← ENNReal.ofReal_mul (by positivity),
          ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul hK0, hτint]

/-- A measurable majorant of `‖A_□‖` whose mean is at most `dM`, under a first-moment bound: the sum
over directions of the face-weighted means of `c`. -/
theorem exists_measurable_majorant_norm_coarseA {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M : ℝ} {c : Ω → Edge d → ℝ} (hc : ∀ ω e, 0 < c ω e)
    (hcm : ∀ e, Measurable fun ω => c ω e) (hmom : MomentBound μ c M 1) (z : Site d) {L : ℕ}
    (hL : 1 ≤ L) :
    ∃ Λ : Ω → ℝ, Measurable Λ ∧ (∀ ω, ‖coarseA (c ω) z L fun e _ => hc ω e‖ ≤ Λ ω) ∧
      ∫⁻ ω, ENNReal.ofReal (Λ ω) ∂μ ≤ ENNReal.ofReal (d * M) := by
  refine ⟨fun ω => ∑ j, ((L : ℝ) ^ d)⁻¹ *
      ∑ e ∈ (edgesOf z L).filter (fun e => e.2 = j), faceWeight z L e * c ω e, ?_, ?_, ?_⟩
  · exact Finset.measurable_sum _ fun j _ =>
      (Finset.measurable_sum _ fun e _ => (hcm e).const_mul _).const_mul _
  · intro ω
    exact norm_coarseA_le (c ω) z L fun e _ => hc ω e
  · have h := lintegral_rpow_face_mean_sum_le (q := 1) le_rfl (fun ω e => (hc ω e).le) hcm
      (fun e => (hmom e).1) z hL
    simp only [ENNReal.rpow_one] at h
    rwa [ENNReal.ofReal_mul (Nat.cast_nonneg d), ENNReal.ofReal_natCast]

/-- A measurable majorant of `‖B_□‖` whose mean is at most `dM`, under a first-moment bound: the sum
over directions of the face-weighted means of `c⁻¹`. -/
theorem exists_measurable_majorant_norm_coarseB {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M : ℝ} {c : Ω → Edge d → ℝ} (hc : ∀ ω e, 0 < c ω e)
    (hcm : ∀ e, Measurable fun ω => c ω e) (hmom : MomentBound μ c M 1) (z : Site d) {L : ℕ}
    (hL : 1 ≤ L) :
    ∃ Λ : Ω → ℝ, Measurable Λ ∧ (∀ ω, ‖coarseB (c ω) z L fun e _ => hc ω e‖ ≤ Λ ω) ∧
      ∫⁻ ω, ENNReal.ofReal (Λ ω) ∂μ ≤ ENNReal.ofReal (d * M) := by
  have hK : ∀ e, ∫⁻ ω, ENNReal.ofReal (c ω e)⁻¹ ^ (1 : ℝ) ∂μ ≤ ENNReal.ofReal M ^ (1 : ℝ) :=
    fun e => by
      refine le_of_eq_of_le (lintegral_congr fun ω => ?_) (hmom e).2
      rw [ENNReal.ofReal_inv_of_pos (hc ω e), ENNReal.inv_rpow, ENNReal.rpow_neg]
  refine ⟨fun ω => ∑ j, ((L : ℝ) ^ d)⁻¹ *
      ∑ e ∈ (edgesOf z L).filter (fun e => e.2 = j), faceWeight z L e * (c ω e)⁻¹, ?_, ?_, ?_⟩
  · exact Finset.measurable_sum _ fun j _ =>
      (Finset.measurable_sum _ fun e _ => ((hcm e).inv).const_mul _).const_mul _
  · intro ω
    exact norm_coarseB_le (c ω) z L fun e _ => hc ω e
  · have h := lintegral_rpow_face_mean_sum_le (q := 1) (g := fun ω e => (c ω e)⁻¹) le_rfl
      (fun ω e => inv_nonneg.mpr (hc ω e).le) (fun e => (hcm e).inv) hK z hL
    simp only [ENNReal.rpow_one] at h
    rwa [ENNReal.ofReal_mul (Nat.cast_nonneg d), ENNReal.ofReal_natCast]

/-- **The fluctuations are controlled by the square root of the gap** (proof of `p:coarse`).
For every cube of side `L ≥ 1`: `E‖A_□ - b(L)⁻¹ Id‖ ≤ d M² √(a(L) - b(L)⁻¹)` and
`E‖B_□ - a(L)⁻¹ Id‖ ≤ d M² √(a(L) - b(L)⁻¹)`. Route (proof of `p:coarse`): duality `A⁻¹ ⪯ B` gives
`(A - w)A⁻¹(A - w) ⪯ A - 2w + w²B`, so `‖A - w‖² ≤ ‖A‖ tr(A - 2w + w²B)` (operator norm of a
positive matrix is at most its trace), and Cauchy–Schwarz in `ω`: `E‖A - w‖ ≤ (E‖A‖)^{1/2}
(d(a - 2w + w² b))^{1/2}`, which is `(dM)^{1/2}(d(a - b⁻¹))^{1/2}` for `w = b⁻¹`; for `B` use the
symmetric duality and `b - a⁻¹ = b(a - b⁻¹)/a ≤ M²(a - b⁻¹)`. -/
theorem coarse_dev_le_sqrt_gap (hd : 1 ≤ d) {M : ℝ} (hM : 1 ≤ M) {Ω : Type u}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {c : Ω → Edge d → ℝ}
    (hc : ∀ ω e, 0 < c ω e) (hcm : ∀ e, Measurable fun ω => c ω e)
    (hmom : MomentBound μ c M 1) {a b : ℕ → ℝ} (hab : CubeMeans μ c hc a b)
    (hbd : ∀ L : ℕ, 1 ≤ L → M⁻¹ ≤ a L ∧ a L ≤ M ∧ M⁻¹ ≤ b L ∧ b L ≤ M ∧ 1 ≤ a L * b L)
    (z : Site d) {L : ℕ} (hL : 1 ≤ L) :
    ∫⁻ ω, ‖coarseA (c ω) z L (fun e _ => hc ω e) - (b L)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)‖ₑ
        ∂μ ≤ ENNReal.ofReal (d * M ^ 2 * Real.sqrt (a L - (b L)⁻¹)) ∧
      ∫⁻ ω, ‖coarseB (c ω) z L (fun e _ => hc ω e) - (a L)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)‖ₑ
        ∂μ ≤ ENNReal.ofReal (d * M ^ 2 * Real.sqrt (a L - (b L)⁻¹)) := by
  obtain ⟨ha1, ha2, hb1, hb2, hab1⟩ := hbd L hL
  have hM0 : 0 < M := by linarith
  have ha0 : 0 < a L := lt_of_lt_of_le (inv_pos.2 hM0) ha1
  have hb0 : 0 < b L := lt_of_lt_of_le (inv_pos.2 hM0) hb1
  have hdd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hdM : 0 ≤ (d : ℝ) * M := mul_nonneg hdd hM0.le
  set g : ℝ := a L - (b L)⁻¹ with hg
  have hg0 : 0 ≤ g := by
    rw [hg, sub_nonneg, inv_le_iff_one_le_mul₀ hb0]
    linarith
  have hsg : Real.sqrt g ^ 2 = g := Real.sq_sqrt hg0
  have hM4 : M ≤ M ^ 4 := by
    have : M ^ 1 ≤ M ^ 4 := pow_le_pow_right₀ hM (by norm_num)
    simpa using this
  have hmeanA : ∀ i, ∫ ω, coarseA (c ω) z L (fun e _ => hc ω e) i i ∂μ = a L := fun i => by
    simpa using (hab z L hL i i).1
  have hmeanB : ∀ i, ∫ ω, coarseB (c ω) z L (fun e _ => hc ω e) i i ∂μ = b L := fun i => by
    simpa using (hab z L hL i i).2
  have hdual : ∀ ω (p q : Fin d → ℝ), 2 * (p ⬝ᵥ q) ≤
      p ⬝ᵥ (coarseA (c ω) z L (fun e _ => hc ω e) *ᵥ p) +
        q ⬝ᵥ (coarseB (c ω) z L (fun e _ => hc ω e) *ᵥ q) := fun ω p q =>
    two_mul_dotProduct_le_coarse (c ω) z hL (fun e _ => hc ω e) p q
  constructor
  · obtain ⟨Λ, hΛm, hΛ, hΛK⟩ := exists_measurable_majorant_norm_coarseA hc hcm hmom z hL
    refine (lintegral_enorm_sub_smul_one_le
      (X := fun ω => coarseA (c ω) z L (fun e _ => hc ω e))
      (Y := fun ω => coarseB (c ω) z L (fun e _ => hc ω e))
      (fun ω => (coarseA_spec (c ω) z L (fun e _ => hc ω e)).1) hdual hΛm hΛ hdM hΛK
      (fun i => (integrable_coarse_entry hc hcm hmom z i i).1)
      (fun i => (integrable_coarse_entry hc hcm hmom z i i).2) (b L)⁻¹).trans ?_
    simp only [hmeanA, hmeanB]
    refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩)
    have hsum : ∑ _i : Fin d, (a L - 2 * (b L)⁻¹ + ((b L)⁻¹) ^ 2 * b L) = d * g := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hg]
      congr 1
      field_simp
      ring
    rw [hsum, mul_pow, mul_pow, hsg]
    have h1 : (d : ℝ) * M * (d * g) = d ^ 2 * (M * g) := by ring
    rw [h1]
    have h2 : M * g ≤ M ^ 4 * g := mul_le_mul_of_nonneg_right hM4 hg0
    have h3 : (0 : ℝ) ≤ d ^ 2 := sq_nonneg _
    calc (d : ℝ) ^ 2 * (M * g) ≤ d ^ 2 * (M ^ 4 * g) := mul_le_mul_of_nonneg_left h2 h3
      _ = d ^ 2 * (M ^ 2) ^ 2 * g := by ring
  · obtain ⟨Λ, hΛm, hΛ, hΛK⟩ := exists_measurable_majorant_norm_coarseB hc hcm hmom z hL
    refine (lintegral_enorm_sub_smul_one_le
      (X := fun ω => coarseB (c ω) z L (fun e _ => hc ω e))
      (Y := fun ω => coarseA (c ω) z L (fun e _ => hc ω e))
      (fun ω => (coarseB_spec (c ω) z L (fun e _ => hc ω e)).1)
      (fun ω p q => by
        have h := hdual ω q p
        rw [dotProduct_comm q p] at h
        linarith) hΛm hΛ hdM hΛK
      (fun i => (integrable_coarse_entry hc hcm hmom z i i).2)
      (fun i => (integrable_coarse_entry hc hcm hmom z i i).1) (a L)⁻¹).trans ?_
    simp only [hmeanA, hmeanB]
    refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩)
    have hsum : ∑ _i : Fin d, (b L - 2 * (a L)⁻¹ + ((a L)⁻¹) ^ 2 * a L) =
        d * (b L - (a L)⁻¹) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      congr 1
      field_simp
      ring
    have hba : b L - (a L)⁻¹ ≤ M ^ 2 * g := by
      have e : b L - (a L)⁻¹ = b L * (a L)⁻¹ * g := by
        rw [hg]
        field_simp
      rw [e]
      have h1 : b L * (a L)⁻¹ ≤ M * M := by
        refine mul_le_mul hb2 ?_ (inv_nonneg.2 ha0.le) hM0.le
        rw [inv_le_comm₀ ha0 hM0]
        exact ha1
      calc b L * (a L)⁻¹ * g ≤ M * M * g := mul_le_mul_of_nonneg_right h1 hg0
        _ = M ^ 2 * g := by ring
    rw [hsum, mul_pow, mul_pow, hsg]
    have h1 : (d : ℝ) * M * (d * (b L - (a L)⁻¹)) = d ^ 2 * (M * (b L - (a L)⁻¹)) := by ring
    rw [h1]
    have h2 : M * (b L - (a L)⁻¹) ≤ M ^ 4 * g :=
      calc M * (b L - (a L)⁻¹) ≤ M * (M ^ 2 * g) := mul_le_mul_of_nonneg_left hba hM0.le
        _ = M ^ 3 * g := by ring
        _ ≤ M ^ 4 * g := mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ hM (by norm_num)) hg0
    have h3 : (0 : ℝ) ≤ d ^ 2 := sq_nonneg _
    calc (d : ℝ) ^ 2 * (M * (b L - (a L)⁻¹)) ≤ d ^ 2 * (M ^ 4 * g) :=
          mul_le_mul_of_nonneg_left h2 h3
      _ = d ^ 2 * (M ^ 2) ^ 2 * g := by ring

end LatticeHC

end
