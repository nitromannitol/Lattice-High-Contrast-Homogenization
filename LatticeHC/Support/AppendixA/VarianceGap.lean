import LatticeHC.Model
import LatticeHC.Support.AppendixA.AntitoneMeans
import LatticeHC.Support.AppendixA.BlockAverageVariance
import LatticeHC.Support.AppendixA.CoarseComparison
import LatticeHC.Support.AppendixA.CoarseDefs
import LatticeHC.Support.AppendixA.CoarseDuality
import LatticeHC.Support.AppendixA.CoarseEntryIntegrable
import LatticeHC.Support.AppendixA.CoarseFirstRecursion
import LatticeHC.Support.AppendixA.CoarseFrozenForm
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
import LatticeHC.Support.AppendixA.EffectiveConductivityProvider
import LatticeHC.Support.AppendixA.EffectivePositive
import LatticeHC.Support.AppendixA.EffectiveUpper
import LatticeHC.Support.AppendixA.ExpectedCubeForms
import LatticeHC.Support.AppendixA.FaceWeight
import LatticeHC.Support.AppendixA.FiniteRangeFrozenForm
import LatticeHC.Support.AppendixA.FiniteRangeTransfer
import LatticeHC.Support.AppendixA.FluctuationGap
import LatticeHC.Support.AppendixA.GapApproximation
import LatticeHC.Support.AppendixA.HarmonicCoordinate
import LatticeHC.Support.AppendixA.HypMoments
import LatticeHC.Support.AppendixA.MeanProduct
import LatticeHC.Support.AppendixA.MeanTiles
import LatticeHC.Support.AppendixA.PartitionAverageA
import LatticeHC.Support.AppendixA.PartitionAverageB
import LatticeHC.Support.AppendixA.Sandwich
import LatticeHC.Support.AppendixA.ScalarMeans
import LatticeHC.Support.AppendixA.UniverseReduction
import LatticeHC.Support.AppendixA.VarianceFluct

/-!
# The variance bound in terms of the decrease of the gap

The variance bound (e:FR-var) of `p:finite-range`: `v_k ≤ K(3^{−d(k−ℓ)} +
(δ_ℓ − δ_k)^{2/3})` for a finite-range law and `3^ℓ > R`. The children's average `S` dominates
`𝐗_{□_k}`, the trace of `S − 𝐗_{□_k}` has mean controlled by the decrease of the gap, Hölder's
inequality with a fourth moment gives the power `2/3`, and the concentration of block averages
bounds the fluctuation of `S`.
-/

universe u

open MeasureTheory ProbabilityTheory Filter Topology LatticeProb Matrix
open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- A matrix whose quadratic form is nonnegative has nonnegative diagonal entries. -/
theorem diag_nonneg_of_form_nonneg {Z : Matrix (Fin d) (Fin d) ℝ}
    (h : ∀ p : Fin d → ℝ, 0 ≤ p ⬝ᵥ (Z *ᵥ p)) (i : Fin d) : 0 ≤ Z i i := by
  have := h (Pi.single i 1)
  simpa [Matrix.mulVec_single_one] using this

/-- A symmetric matrix whose quadratic form is nonnegative has `|Z i j| ≤ (Z i i + Z j j) / 2`:
test the form against `eᵢ ± eⱼ`. -/
theorem abs_entry_le_half_diag_of_form_nonneg {Z : Matrix (Fin d) (Fin d) ℝ} (hZ : Z.IsSymm)
    (h : ∀ p : Fin d → ℝ, 0 ≤ p ⬝ᵥ (Z *ᵥ p)) (i j : Fin d) :
    |Z i j| ≤ (Z i i + Z j j) / 2 := by
  have h1 := h (Pi.single i 1 + Pi.single j 1)
  have h2 := h (Pi.single i 1 - Pi.single j 1)
  have hs : Z j i = Z i j := hZ.apply i j
  simp [Matrix.mulVec_add, Matrix.mulVec_sub, dotProduct_add, dotProduct_sub, add_dotProduct,
    sub_dotProduct] at h1 h2
  rw [abs_le]
  constructor <;> linarith

/-- **The operator norm of a positive semidefinite matrix is at most `d` times its trace.** -/
theorem opNorm_le_card_mul_trace_of_form_nonneg {Z : Matrix (Fin d) (Fin d) ℝ} (hZ : Z.IsSymm)
    (h : ∀ p : Fin d → ℝ, 0 ≤ p ⬝ᵥ (Z *ᵥ p)) : ‖Z‖ ≤ d * ∑ i, Z i i := by
  have hdiag := diag_nonneg_of_form_nonneg h
  have htr : 0 ≤ ∑ i, Z i i := Finset.sum_nonneg fun i _ => hdiag i
  have hle : ∀ i, Z i i ≤ ∑ i, Z i i := fun i =>
    Finset.single_le_sum (f := fun i => Z i i) (fun i _ => hdiag i) (Finset.mem_univ i)
  have hent : ∀ i j, Z i j ^ 2 ≤ (∑ i, Z i i) ^ 2 := fun i j => by
    have h1 := abs_entry_le_half_diag_of_form_nonneg hZ h i j
    have h2 : |Z i j| ≤ ∑ i, Z i i := by linarith [hle i, hle j]
    exact sq_le_sq.2 (by rwa [abs_of_nonneg htr])
  have hsq : ‖Z‖ ^ 2 ≤ (d * ∑ i, Z i i) ^ 2 := by
    calc ‖Z‖ ^ 2 ≤ ∑ i, ∑ j, Z i j ^ 2 := opNorm_sq_le_sum_sq_entries Z
      _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, (∑ i, Z i i) ^ 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hent i j
      _ = (d * ∑ i, Z i i) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  exact le_of_sq_le_sq hsq (mul_nonneg (Nat.cast_nonneg d) htr)

/-- A symmetric matrix squeezed between `0` and `S` in the sense of quadratic forms has operator
norm at most that of `S`. -/
theorem opNorm_le_opNorm_of_form_le {Z S : Matrix (Fin d) (Fin d) ℝ} (hZ : Z.IsSymm)
    (h0 : ∀ p : Fin d → ℝ, 0 ≤ p ⬝ᵥ (Z *ᵥ p))
    (hle : ∀ p : Fin d → ℝ, p ⬝ᵥ (Z *ᵥ p) ≤ p ⬝ᵥ (S *ᵥ p)) : ‖Z‖ ≤ ‖S‖ := by
  refine opNorm_le_of_abs_dotProduct_le hZ (norm_nonneg _) fun p => ?_
  rw [abs_of_nonneg (h0 p)]
  exact (hle p).trans ((le_abs_self _).trans (abs_dotProduct_mulVec_le_opNorm S p))

/-- **Hölder interpolation between the first and the fourth moments**:
`E f² ≤ (E f)^{2/3} (E f⁴)^{1/3}`. -/
theorem lintegral_sq_le_rpow_mul_rpow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ≥0∞} (hf : AEMeasurable f μ) :
    ∫⁻ ω, f ω ^ (2 : ℝ) ∂μ ≤
      (∫⁻ ω, f ω ∂μ) ^ ((2 : ℝ) / 3) * (∫⁻ ω, f ω ^ (4 : ℝ) ∂μ) ^ ((1 : ℝ) / 3) := by
  have hpq : (3 / 2 : ℝ).HolderConjugate 3 :=
    Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq (f := fun ω => f ω ^ ((2 : ℝ) / 3))
    (g := fun ω => f ω ^ ((4 : ℝ) / 3)) (hf.pow_const _) (hf.pow_const _)
  have e1 : ∀ ω, (f ω ^ ((2 : ℝ) / 3)) * (f ω ^ ((4 : ℝ) / 3)) = f ω ^ (2 : ℝ) := fun ω => by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
  have e2 : ∀ ω, (f ω ^ ((2 : ℝ) / 3)) ^ (3 / 2 : ℝ) = f ω := fun ω => by
    rw [← ENNReal.rpow_mul]
    norm_num
  have e3 : ∀ ω, (f ω ^ ((4 : ℝ) / 3)) ^ (3 : ℝ) = f ω ^ (4 : ℝ) := fun ω => by
    rw [← ENNReal.rpow_mul]
    norm_num
  simp only [Pi.mul_apply, e1, e2, e3] at h
  have h1 : 1 / (3 / 2 : ℝ) = 2 / 3 := by norm_num
  rw [h1] at h
  exact h

/-- **Second moment of a nonnegative excess.** Let `Y ⪯ S` be random symmetric matrices with
`Y ⪰ 0`, with integrable diagonal entries of means `s` and `y`, and `E ‖S‖⁴ ≤ Q`. Then
`E ‖S - Y‖² ≤ (d² (s - y))^{2/3} Q^{1/3}`: `S - Y ⪰ 0` has norm at most `d` times its trace, whose
mean is `d (s - y)`, and at most `‖S‖`; conclude by Hölder. -/
theorem lintegral_sq_norm_sub_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S Y : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hSm : ∀ i j, Measurable fun ω => S ω i j) (hYm : ∀ i j, Measurable fun ω => Y ω i j)
    (hSs : ∀ ω, (S ω).IsSymm) (hYs : ∀ ω, (Y ω).IsSymm)
    (hY0 : ∀ ω p, 0 ≤ p ⬝ᵥ (Y ω *ᵥ p)) (hle : ∀ ω p, p ⬝ᵥ (Y ω *ᵥ p) ≤ p ⬝ᵥ (S ω *ᵥ p))
    (hSi : ∀ i, Integrable (fun ω => S ω i i) μ) (hYi : ∀ i, Integrable (fun ω => Y ω i i) μ)
    {s y : ℝ} (hs : ∀ i, ∫ ω, S ω i i ∂μ = s) (hy : ∀ i, ∫ ω, Y ω i i ∂μ = y) {Q : ℝ≥0∞}
    (hQ : ∫⁻ ω, ENNReal.ofReal ‖S ω‖ ^ (4 : ℝ) ∂μ ≤ Q) :
    ∫⁻ ω, ENNReal.ofReal ‖S ω - Y ω‖ ^ (2 : ℝ) ∂μ ≤
      ENNReal.ofReal (d * (d * (s - y))) ^ ((2 : ℝ) / 3) * Q ^ ((1 : ℝ) / 3) := by
  have hZs : ∀ ω, (S ω - Y ω).IsSymm := fun ω => (hSs ω).sub (hYs ω)
  have hform : ∀ ω p, p ⬝ᵥ ((S ω - Y ω) *ᵥ p) = p ⬝ᵥ (S ω *ᵥ p) - p ⬝ᵥ (Y ω *ᵥ p) := fun ω p => by
    rw [Matrix.sub_mulVec, dotProduct_sub]
  have hZ0 : ∀ ω p, 0 ≤ p ⬝ᵥ ((S ω - Y ω) *ᵥ p) := fun ω p => by
    rw [hform]
    linarith [hle ω p]
  have hZS : ∀ ω p, p ⬝ᵥ ((S ω - Y ω) *ᵥ p) ≤ p ⬝ᵥ (S ω *ᵥ p) := fun ω p => by
    rw [hform]
    linarith [hY0 ω p]
  have hZm : ∀ i j, Measurable fun ω => (S ω - Y ω) i j := fun i j => by
    simp only [Matrix.sub_apply]
    exact (hSm i j).sub (hYm i j)
  have hfm : Measurable fun ω => ENNReal.ofReal ‖S ω - Y ω‖ :=
    ENNReal.measurable_ofReal.comp (measurable_norm_of_measurable_entries hZm)
  have htrint : Integrable (fun ω => ∑ i, (S ω - Y ω) i i) μ :=
    integrable_finsetSum _ fun i _ => by
      simp only [Matrix.sub_apply]
      exact (hSi i).sub (hYi i)
  have htrmean : ∫ ω, ∑ i, (S ω - Y ω) i i ∂μ = d * (s - y) := by
    rw [integral_finsetSum _ fun i _ => by
      simp only [Matrix.sub_apply]
      exact (hSi i).sub (hYi i)]
    simp only [Matrix.sub_apply]
    rw [Finset.sum_congr rfl fun i _ => integral_sub (hSi i) (hYi i)]
    simp only [hs, hy, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hE : ∫⁻ ω, ENNReal.ofReal ‖S ω - Y ω‖ ∂μ ≤ ENNReal.ofReal (d * (d * (s - y))) := by
    calc ∫⁻ ω, ENNReal.ofReal ‖S ω - Y ω‖ ∂μ
        ≤ ∫⁻ ω, ENNReal.ofReal (d * ∑ i, (S ω - Y ω) i i) ∂μ :=
          lintegral_mono fun ω => ENNReal.ofReal_le_ofReal
            (opNorm_le_card_mul_trace_of_form_nonneg (hZs ω) (hZ0 ω))
      _ = ENNReal.ofReal (∫ ω, (d : ℝ) * ∑ i, (S ω - Y ω) i i ∂μ) := by
          refine (ofReal_integral_eq_lintegral_ofReal (htrint.const_mul _)
            (Filter.Eventually.of_forall fun ω => ?_)).symm
          exact mul_nonneg (Nat.cast_nonneg d)
            (Finset.sum_nonneg fun i _ => diag_nonneg_of_form_nonneg (hZ0 ω) i)
      _ = ENNReal.ofReal (d * (d * (s - y))) := by
          rw [integral_const_mul, htrmean]
  have h4 : ∫⁻ ω, ENNReal.ofReal ‖S ω - Y ω‖ ^ (4 : ℝ) ∂μ ≤ Q := by
    refine le_trans (lintegral_mono fun ω => ?_) hQ
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
      (opNorm_le_opNorm_of_form_le (hZs ω) (hZ0 ω) (hZS ω))) (by norm_num)
  calc ∫⁻ ω, ENNReal.ofReal ‖S ω - Y ω‖ ^ (2 : ℝ) ∂μ
      ≤ (∫⁻ ω, ENNReal.ofReal ‖S ω - Y ω‖ ∂μ) ^ ((2 : ℝ) / 3) *
        (∫⁻ ω, ENNReal.ofReal ‖S ω - Y ω‖ ^ (4 : ℝ) ∂μ) ^ ((1 : ℝ) / 3) :=
        lintegral_sq_le_rpow_mul_rpow hfm.aemeasurable
    _ ≤ _ := by
        gcongr

/-- **`L^q` bound for an average of random matrices.** If `E ‖X y‖^q ≤ K` for each of the `N`
matrices `X y`, `y ∈ s`, then the average `N⁻¹ ∑ X y` has `E ‖·‖^q ≤ K` (triangle inequality and
Jensen's inequality for the uniform weights). -/
theorem lintegral_norm_avg_rpow_le {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) (X : ι → Ω → Matrix (Fin d) (Fin d) ℝ) {N : ℝ} (hN : (s.card : ℝ) = N)
    (hN0 : N ≠ 0) (hXm : ∀ y i j, Measurable fun ω => X y ω i j) {q : ℝ} (hq : 1 ≤ q)
    {K : ℝ≥0∞} (hK : ∀ y ∈ s, ∫⁻ ω, ENNReal.ofReal ‖X y ω‖ ^ q ∂μ ≤ K) :
    ∫⁻ ω, ENNReal.ofReal ‖N⁻¹ • ∑ y ∈ s, X y ω‖ ^ q ∂μ ≤ K := by
  have hNnn : 0 ≤ N := hN ▸ Nat.cast_nonneg _
  have hNpos : 0 < N := lt_of_le_of_ne hNnn (Ne.symm hN0)
  have hw : ∑ y ∈ s, ENNReal.ofReal N⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul
      (Nat.cast_nonneg _), hN, mul_inv_cancel₀ hN0, ENNReal.ofReal_one]
  have hmeas : ∀ y, Measurable fun ω => ENNReal.ofReal ‖X y ω‖ ^ q := fun y =>
    (ENNReal.measurable_ofReal.comp
      (measurable_norm_of_measurable_entries (hXm y))).pow_const q
  have hpt : ∀ ω, ENNReal.ofReal ‖N⁻¹ • ∑ y ∈ s, X y ω‖ ≤
      ∑ y ∈ s, ENNReal.ofReal N⁻¹ * ENNReal.ofReal ‖X y ω‖ := fun ω => by
    have hrhs : ∑ y ∈ s, ENNReal.ofReal N⁻¹ * ENNReal.ofReal ‖X y ω‖ =
        ENNReal.ofReal (∑ y ∈ s, N⁻¹ * ‖X y ω‖) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun y _ => mul_nonneg (inv_nonneg.2 hNnn) (norm_nonneg _)]
      exact Finset.sum_congr rfl fun y _ => (ENNReal.ofReal_mul (inv_nonneg.2 hNnn)).symm
    rw [hrhs]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 hNnn),
      ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.2 hNnn)
  calc ∫⁻ ω, ENNReal.ofReal ‖N⁻¹ • ∑ y ∈ s, X y ω‖ ^ q ∂μ
      ≤ ∫⁻ ω, ∑ y ∈ s, ENNReal.ofReal N⁻¹ * ENNReal.ofReal ‖X y ω‖ ^ q ∂μ :=
        lintegral_mono fun ω => (ENNReal.rpow_le_rpow (hpt ω) (by linarith)).trans
          (ENNReal.rpow_arith_mean_le_arith_mean_rpow s _ _ hw hq)
    _ = ∑ y ∈ s, ENNReal.ofReal N⁻¹ * ∫⁻ ω, ENNReal.ofReal ‖X y ω‖ ^ q ∂μ := by
        rw [lintegral_finsetSum _ fun y _ => (hmeas y).const_mul _]
        exact Finset.sum_congr rfl fun y _ => lintegral_const_mul _ (hmeas y)
    _ ≤ ∑ y ∈ s, ENNReal.ofReal N⁻¹ * K := Finset.sum_le_sum fun y hy => by gcongr; exact hK y hy
    _ = K := by rw [← Finset.sum_mul, hw, one_mul]

/-- The average `S_A` over the children of `□_k` is symmetric. -/
theorem isSymm_childAvgA (c : Edge d → ℝ) (hc : ∀ e, 0 < c e) (ℓ k : ℕ) :
    (childAvgA c hc ℓ k).IsSymm := by
  unfold childAvgA
  refine Matrix.IsSymm.smul ?_ _
  unfold Matrix.IsSymm
  rw [Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun y _ => (coarseA_spec c _ _ fun e _ => hc e).1.eq

/-- The average `S_B` over the children of `□_k` is symmetric. -/
theorem isSymm_childAvgB (c : Edge d → ℝ) (hc : ∀ e, 0 < c e) (ℓ k : ℕ) :
    (childAvgB c hc ℓ k).IsSymm := by
  unfold childAvgB
  refine Matrix.IsSymm.smul ?_ _
  unfold Matrix.IsSymm
  rw [Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun y _ => (coarseB_spec c _ _ fun e _ => hc e).1.eq

/-- The entries of `S_A`: the average of the entries of the children. -/
theorem childAvgA_apply (c : Edge d → ℝ) (hc : ∀ e, 0 < c e) (ℓ k : ℕ) (i j : Fin d) :
    childAvgA c hc ℓ k i j = ((3 : ℝ) ^ (d * (k - ℓ)))⁻¹ *
      ∑ y ∈ Fintype.piFinset fun _ : Fin d => Finset.range (3 ^ (k - ℓ)),
        coarseA c (fun i => (3 ^ ℓ * y i : ℤ)) (3 ^ ℓ) (fun e _ => hc e) i j := by
  simp [childAvgA, Matrix.sum_apply]

/-- The entries of `S_B`: the average of the entries of the children. -/
theorem childAvgB_apply (c : Edge d → ℝ) (hc : ∀ e, 0 < c e) (ℓ k : ℕ) (i j : Fin d) :
    childAvgB c hc ℓ k i j = ((3 : ℝ) ^ (d * (k - ℓ)))⁻¹ *
      ∑ y ∈ Fintype.piFinset fun _ : Fin d => Finset.range (3 ^ (k - ℓ)),
        coarseB c (fun i => (3 ^ ℓ * y i : ℤ)) (3 ^ ℓ) (fun e _ => hc e) i j := by
  simp [childAvgB, Matrix.sum_apply]

/-- The entries of `S_A` are measurable. -/
theorem measurable_childAvgA_apply {Ω : Type*} [MeasurableSpace Ω] {c : Ω → Edge d → ℝ}
    (hcm : ∀ e, Measurable fun ω => c ω e) (hc : ∀ ω e, 0 < c ω e) (ℓ k : ℕ) (i j : Fin d) :
    Measurable fun ω => childAvgA (c ω) (hc ω) ℓ k i j := by
  simp only [childAvgA_apply]
  exact (Finset.measurable_sum _ fun y _ => measurable_coarseA_cube hcm hc _ _ i j).const_mul _

/-- The entries of `S_B` are measurable. -/
theorem measurable_childAvgB_apply {Ω : Type*} [MeasurableSpace Ω] {c : Ω → Edge d → ℝ}
    (hcm : ∀ e, Measurable fun ω => c ω e) (hc : ∀ ω e, 0 < c ω e) (ℓ k : ℕ) (i j : Fin d) :
    Measurable fun ω => childAvgB (c ω) (hc ω) ℓ k i j := by
  simp only [childAvgB_apply]
  exact (Finset.measurable_sum _ fun y _ => measurable_coarseB_cube hcm hc _ _ i j).const_mul _

/-- **Means of the block averages.** Under stationarity, `E (S_A)ᵢⱼ = E (A_{□_ℓ})ᵢⱼ`: every
child has the law of `□_ℓ`. -/
theorem integral_childAvgA_apply {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M : ℝ} {c : Ω → Edge d → ℝ} (hc : ∀ ω e, 0 < c ω e)
    (hcm : ∀ e, Measurable fun ω => c ω e) (hmom : MomentBound μ c M 1)
    (hst : IsEdgeShiftStationary (μ.map c)) {a : ℝ} (ℓ k : ℕ) (i j : Fin d)
    (hab : ∫ ω, triadicA c hc ℓ ω i j ∂μ = a * (1 : Matrix (Fin d) (Fin d) ℝ) i j) :
    ∫ ω, childAvgA (c ω) (hc ω) ℓ k i j ∂μ = a * (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
  have hL : 1 ≤ 3 ^ ℓ := Nat.one_le_pow _ _ (by norm_num)
  have hψ : Measurable fun p : (Fin d → Fin d → ℝ) × (Fin d → Fin d → ℝ) => p.1 i j :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_fst)
  have hmean : ∀ z : Site d, ∫ ω, coarseA (c ω) z (3 ^ ℓ) (fun e _ => hc ω e) i j ∂μ =
      a * (1 : Matrix (Fin d) (Fin d) ℝ) i j := fun z => by
    have h := (integral_memLp_coarsePair_shift hc hcm hst z (3 ^ ℓ) hψ).1
    exact h.trans hab
  simp only [childAvgA_apply]
  rw [integral_const_mul, integral_finsetSum _ fun y _ =>
    (integrable_coarse_entry hc hcm hmom _ i j).1]
  simp only [hmean, Finset.sum_const, nsmul_eq_mul, card_child_index]
  push_cast
  field_simp

/-- **Means of the block averages.** Under stationarity, `E (S_B)ᵢⱼ = E (B_{□_ℓ})ᵢⱼ`: every
child has the law of `□_ℓ`. -/
theorem integral_childAvgB_apply {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M : ℝ} {c : Ω → Edge d → ℝ} (hc : ∀ ω e, 0 < c ω e)
    (hcm : ∀ e, Measurable fun ω => c ω e) (hmom : MomentBound μ c M 1)
    (hst : IsEdgeShiftStationary (μ.map c)) {b : ℝ} (ℓ k : ℕ) (i j : Fin d)
    (hab : ∫ ω, triadicB c hc ℓ ω i j ∂μ = b * (1 : Matrix (Fin d) (Fin d) ℝ) i j) :
    ∫ ω, childAvgB (c ω) (hc ω) ℓ k i j ∂μ = b * (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
  have hL : 1 ≤ 3 ^ ℓ := Nat.one_le_pow _ _ (by norm_num)
  have hψ : Measurable fun p : (Fin d → Fin d → ℝ) × (Fin d → Fin d → ℝ) => p.2 i j :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_snd)
  have hmean : ∀ z : Site d, ∫ ω, coarseB (c ω) z (3 ^ ℓ) (fun e _ => hc ω e) i j ∂μ =
      b * (1 : Matrix (Fin d) (Fin d) ℝ) i j := fun z => by
    have h := (integral_memLp_coarsePair_shift hc hcm hst z (3 ^ ℓ) hψ).1
    exact h.trans hab
  simp only [childAvgB_apply]
  rw [integral_const_mul, integral_finsetSum _ fun y _ =>
    (integrable_coarse_entry hc hcm hmom _ i j).2]
  simp only [hmean, Finset.sum_const, nsmul_eq_mul, card_child_index]
  push_cast
  field_simp

/-- **`L^q` bounds for the block averages.** Under a moment bound of order `q ≥ 1`,
`E ‖S_A‖^q ≤ (dM)^q` and `E ‖S_B‖^q ≤ (dM)^q`: each child satisfies the bound
(`lintegral_norm_coarse_pow_le`) and an average does too. -/
theorem lintegral_norm_childAvg_rpow_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M q : ℝ} {c : Ω → Edge d → ℝ} (hc : ∀ ω e, 0 < c ω e)
    (hcm : ∀ e, Measurable fun ω => c ω e) (hmom : MomentBound μ c M q) (hq : 1 ≤ q)
    (ℓ k : ℕ) :
    ∫⁻ ω, ENNReal.ofReal ‖childAvgA (c ω) (hc ω) ℓ k‖ ^ q ∂μ ≤ ENNReal.ofReal (d * M) ^ q ∧
      ∫⁻ ω, ENNReal.ofReal ‖childAvgB (c ω) (hc ω) ℓ k‖ ^ q ∂μ ≤ ENNReal.ofReal (d * M) ^ q := by
  have hL : 1 ≤ 3 ^ ℓ := Nat.one_le_pow _ _ (by norm_num)
  have hN : ((Fintype.piFinset fun _ : Fin d => Finset.range (3 ^ (k - ℓ))).card : ℝ) =
      (3 : ℝ) ^ (d * (k - ℓ)) := by
    rw [card_child_index]
    push_cast
    rfl
  have hN0 : ((3 : ℝ) ^ (d * (k - ℓ))) ≠ 0 := by positivity
  constructor
  · exact lintegral_norm_avg_rpow_le (μ := μ) _
      (fun (y : Fin d → ℕ) ω => coarseA (c ω) (fun i => (3 ^ ℓ * y i : ℤ)) (3 ^ ℓ)
        (fun e _ => hc ω e)) hN hN0
      (fun y i j => measurable_coarseA_cube hcm hc _ _ i j) hq
      (fun y _ => (lintegral_norm_coarse_pow_le hc hcm hmom hq _ hL).1)
  · exact lintegral_norm_avg_rpow_le (μ := μ) _
      (fun (y : Fin d → ℕ) ω => coarseB (c ω) (fun i => (3 ^ ℓ * y i : ℤ)) (3 ^ ℓ)
        (fun e _ => hc ω e)) hN hN0
      (fun y i j => measurable_coarseB_cube hcm hc _ _ i j) hq
      (fun y _ => (lintegral_norm_coarse_pow_le hc hcm hmom hq _ hL).2)

/-- The diagonal entries of `S_A` are integrable. -/
theorem integrable_childAvgA_apply {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M : ℝ} {c : Ω → Edge d → ℝ} (hc : ∀ ω e, 0 < c ω e)
    (hcm : ∀ e, Measurable fun ω => c ω e) (hmom : MomentBound μ c M 1) (ℓ k : ℕ)
    (i j : Fin d) : Integrable (fun ω => childAvgA (c ω) (hc ω) ℓ k i j) μ := by
  have hL : 1 ≤ 3 ^ ℓ := Nat.one_le_pow _ _ (by norm_num)
  simp only [childAvgA_apply]
  exact (integrable_finsetSum _ fun y _ =>
    (integrable_coarse_entry hc hcm hmom _ i j).1).const_mul _

/-- The diagonal entries of `S_B` are integrable. -/
theorem integrable_childAvgB_apply {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M : ℝ} {c : Ω → Edge d → ℝ} (hc : ∀ ω e, 0 < c ω e)
    (hcm : ∀ e, Measurable fun ω => c ω e) (hmom : MomentBound μ c M 1) (ℓ k : ℕ)
    (i j : Fin d) : Integrable (fun ω => childAvgB (c ω) (hc ω) ℓ k i j) μ := by
  have hL : 1 ≤ 3 ^ ℓ := Nat.one_le_pow _ _ (by norm_num)
  simp only [childAvgB_apply]
  exact (integrable_finsetSum _ fun y _ =>
    (integrable_coarse_entry hc hcm hmom _ i j).2).const_mul _

/-- The matrix `Y - y • 1` is at most `S - s • 1`, plus `S - Y`, plus `s - y`, in norm: write
`Y - y • 1 = (S - s • 1) - (S - Y) + (s - y) • 1`. -/
theorem norm_sub_smul_one_le_add {S Y : Matrix (Fin d) (Fin d) ℝ} {s y : ℝ} (h : y ≤ s) :
    ‖Y - y • (1 : Matrix (Fin d) (Fin d) ℝ)‖ ≤
      ‖S - s • (1 : Matrix (Fin d) (Fin d) ℝ)‖ + ‖S - Y‖ + (s - y) := by
  have h1 : Y - y • (1 : Matrix (Fin d) (Fin d) ℝ) =
      (S - s • (1 : Matrix (Fin d) (Fin d) ℝ)) - (S - Y) +
        (s - y) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [sub_smul]
    abel
  have h2 : ‖(s - y) • (1 : Matrix (Fin d) (Fin d) ℝ)‖ ≤ s - y := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 h)]
    calc (s - y) * ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖ ≤ (s - y) * 1 :=
          mul_le_mul_of_nonneg_left norm_one_matrix_le (sub_nonneg.2 h)
      _ = s - y := mul_one _
  rw [h1]
  calc _ ≤ ‖(S - s • (1 : Matrix (Fin d) (Fin d) ℝ)) - (S - Y)‖ +
        ‖(s - y) • (1 : Matrix (Fin d) (Fin d) ℝ)‖ := norm_add_le _ _
    _ ≤ (‖S - s • (1 : Matrix (Fin d) (Fin d) ℝ)‖ + ‖S - Y‖) + (s - y) :=
        add_le_add (norm_sub_le _ _) h2

/-- **Pointwise splitting of the deviation.** For `Y_A ⪯ S_A`-type pairs with `y ≤ s`:
`max(‖Y_A - y_A‖, ‖Y_B - y_B‖)² ≤ 6 max(‖S_A - s_A‖, ‖S_B - s_B‖)² + 3 ‖S_A - Y_A‖² +
3 ‖S_B - Y_B‖² + 3 ((s_A - y_A)² + (s_B - y_B)²)`. -/
theorem sq_max_norm_sub_smul_one_le {SA YA SB YB : Matrix (Fin d) (Fin d) ℝ}
    {sa ya sb yb : ℝ} (hA : ya ≤ sa) (hB : yb ≤ sb) :
    max ‖YA - ya • (1 : Matrix (Fin d) (Fin d) ℝ)‖ ‖YB - yb • (1 : Matrix (Fin d) (Fin d) ℝ)‖ ^ 2 ≤
      6 * max ‖SA - sa • (1 : Matrix (Fin d) (Fin d) ℝ)‖
        ‖SB - sb • (1 : Matrix (Fin d) (Fin d) ℝ)‖ ^ 2 + 3 * ‖SA - YA‖ ^ 2 + 3 * ‖SB - YB‖ ^ 2 +
        3 * ((sa - ya) ^ 2 + (sb - yb) ^ 2) := by
  have h1 := norm_sub_smul_one_le_add (S := SA) (Y := YA) hA
  have h2 := norm_sub_smul_one_le_add (S := SB) (Y := YB) hB
  have hTA : ‖SA - sa • (1 : Matrix (Fin d) (Fin d) ℝ)‖ ≤
      max ‖SA - sa • (1 : Matrix (Fin d) (Fin d) ℝ)‖ ‖SB - sb • (1 : Matrix (Fin d) (Fin d) ℝ)‖ :=
    le_max_left _ _
  have hTB : ‖SB - sb • (1 : Matrix (Fin d) (Fin d) ℝ)‖ ≤
      max ‖SA - sa • (1 : Matrix (Fin d) (Fin d) ℝ)‖ ‖SB - sb • (1 : Matrix (Fin d) (Fin d) ℝ)‖ :=
    le_max_right _ _
  set T := max ‖SA - sa • (1 : Matrix (Fin d) (Fin d) ℝ)‖ ‖SB - sb • (1 : Matrix (Fin d) (Fin d) ℝ)‖
    with hT
  have hT0 : 0 ≤ T := (norm_nonneg _).trans hTA
  have hxA : ‖YA - ya • (1 : Matrix (Fin d) (Fin d) ℝ)‖ ≤ T + ‖SA - YA‖ + (sa - ya) :=
    h1.trans (by linarith)
  have hxB : ‖YB - yb • (1 : Matrix (Fin d) (Fin d) ℝ)‖ ≤ T + ‖SB - YB‖ + (sb - yb) :=
    h2.trans (by linarith)
  have hUA := norm_nonneg (SA - YA)
  have hUB := norm_nonneg (SB - YB)
  have hsq : ∀ x p q r : ℝ, 0 ≤ x → x ≤ p + q + r → 0 ≤ p → 0 ≤ q → 0 ≤ r →
      x ^ 2 ≤ 3 * (p ^ 2 + q ^ 2 + r ^ 2) := fun x p q r hx hxp hp hq hr => by
    have := pow_le_pow_left₀ hx hxp 2
    nlinarith [sq_nonneg (p - q), sq_nonneg (q - r), sq_nonneg (p - r)]
  have hA0 : 0 ≤ sa - ya := sub_nonneg.2 hA
  have hB0 : 0 ≤ sb - yb := sub_nonneg.2 hB
  have e1 := hsq _ _ _ _ (norm_nonneg _) hxA hT0 hUA hA0
  have e2 := hsq _ _ _ _ (norm_nonneg _) hxB hT0 hUB hB0
  rcases max_choice ‖YA - ya • (1 : Matrix (Fin d) (Fin d) ℝ)‖
      ‖YB - yb • (1 : Matrix (Fin d) (Fin d) ℝ)‖ with h | h <;> rw [h] <;>
    nlinarith [sq_nonneg ‖YA - ya • (1 : Matrix (Fin d) (Fin d) ℝ)‖,
      sq_nonneg ‖YB - yb • (1 : Matrix (Fin d) (Fin d) ℝ)‖]

/-- The `ℝ≥0∞` Hölder term `(ofReal x)^{2/3} ((ofReal q)^4)^{1/3}` is the `ofReal` of the real term
`x^{2/3} (q^4)^{1/3}`, for `x, q ≥ 0`. -/
private lemma ofReal_rpow_two_thirds_mul_eq {x q : ℝ} (hx : 0 ≤ x) (hq : 0 ≤ q) :
    ENNReal.ofReal x ^ ((2 : ℝ) / 3) * (ENNReal.ofReal q ^ (4 : ℝ)) ^ ((1 : ℝ) / 3) =
      ENNReal.ofReal (x ^ ((2 : ℝ) / 3) * (q ^ (4 : ℝ)) ^ ((1 : ℝ) / 3)) := by
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg hx _), ENNReal.ofReal_rpow_of_nonneg hx (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg hq (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hq _) (by norm_num)]

/-- **The `ℝ≥0∞` form of `sq_max_norm_sub_smul_one_le`:** under `ya ≤ sa` and `yb ≤ sb`,
`ofReal (max ‖YA - ya • 1‖ ‖YB - yb • 1‖)²` is at most
`6 ofReal (max ‖SA - sa • 1‖ ‖SB - sb • 1‖)² + 3 ofReal ‖SA - YA‖² + 3 ofReal ‖SB - YB‖²
+ ofReal (3 ((sa - ya)² + (sb - yb)²))`. -/
private lemma ofReal_max_norm_sq_le {SA YA SB YB : Matrix (Fin d) (Fin d) ℝ} {sa ya sb yb : ℝ}
    (hA : ya ≤ sa) (hB : yb ≤ sb) :
    ENNReal.ofReal (max ‖YA - ya • (1 : Matrix (Fin d) (Fin d) ℝ)‖
        ‖YB - yb • (1 : Matrix (Fin d) (Fin d) ℝ)‖) ^ 2 ≤
      6 * ENNReal.ofReal (max ‖SA - sa • (1 : Matrix (Fin d) (Fin d) ℝ)‖
        ‖SB - sb • (1 : Matrix (Fin d) (Fin d) ℝ)‖) ^ 2 +
      3 * ENNReal.ofReal ‖SA - YA‖ ^ 2 + 3 * ENNReal.ofReal ‖SB - YB‖ ^ 2 +
      ENNReal.ofReal (3 * ((sa - ya) ^ 2 + (sb - yb) ^ 2)) := by
  have h := sq_max_norm_sub_smul_one_le (SA := SA) (YA := YA) (SB := SB) (YB := YB) hA hB
  have hmaxG : 0 ≤ max ‖YA - ya • (1 : Matrix (Fin d) (Fin d) ℝ)‖
      ‖YB - yb • (1 : Matrix (Fin d) (Fin d) ℝ)‖ := le_max_of_le_left (norm_nonneg _)
  have hmaxT : 0 ≤ max ‖SA - sa • (1 : Matrix (Fin d) (Fin d) ℝ)‖
      ‖SB - sb • (1 : Matrix (Fin d) (Fin d) ℝ)‖ := le_max_of_le_left (norm_nonneg _)
  have hC0 : 0 ≤ 3 * ((sa - ya) ^ 2 + (sb - yb) ^ 2) := by positivity
  rw [← ENNReal.ofReal_pow hmaxG]
  refine (ENNReal.ofReal_le_ofReal h).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_add (by positivity) hC0, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_pow hmaxT, ENNReal.ofReal_pow (norm_nonneg _),
    ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]

/-- On a probability space, for measurable `T, UA, UB` and a constant `C`, the integral of
`6 T + 3 UA + 3 UB + C` is `6 ∫ T + 3 ∫ UA + 3 ∫ UB + C`. -/
private lemma lintegral_six_add_three_add_three_add_const {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T UA UB : Ω → ℝ≥0∞} (hT : Measurable T)
    (hUA : Measurable UA) (hUB : Measurable UB) (C : ℝ≥0∞) :
    ∫⁻ ω, (6 * T ω + 3 * UA ω + 3 * UB ω + C) ∂μ =
      6 * ∫⁻ ω, T ω ∂μ + 3 * ∫⁻ ω, UA ω ∂μ + 3 * ∫⁻ ω, UB ω ∂μ + C := by
  have hm1 : Measurable fun ω => 6 * T ω := hT.const_mul 6
  have hm12 : Measurable fun ω => 6 * T ω + 3 * UA ω := hm1.add (hUA.const_mul 3)
  rw [lintegral_add_right _ measurable_const, lintegral_add_left hm12, lintegral_add_left hm1,
    lintegral_const_mul _ hT, lintegral_const_mul _ hUA, lintegral_const_mul _ hUB,
    lintegral_const, measure_univ, mul_one]

/-- **The variance bound in terms of the gaps of the means.** For a finite-range law with `ℓ ≤ k`,
`3^ℓ > R`, and means `a`, `b` that are bounded by `M` and satisfy `a k ≤ a ℓ`, `b k ≤ b ℓ`,
`v_k` is at most `6 · 2d3^d 3^{-d(k-ℓ)} · C(M)` (the block average,
`block_average_variance`) plus the second moments of the excesses `S - X_k ⪰ 0` of the block
averages over the coarse-grained matrices (Hölder, from their first moments `d²(a_ℓ - a_k)` and
fourth moments `(dM)⁴`) plus the squared gaps of the means. -/
theorem coarseDeviation_le_gap_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M R : ℝ} {c : Ω → Edge d → ℝ} (hc : ∀ ω e, 0 < c ω e)
    (hcm : ∀ e, Measurable fun ω => c ω e) (hlaw : IsFiniteRangeLaw d M R μ c) {a b : ℕ → ℝ}
    (hab : ∀ n i j, ∫ ω, triadicA c hc n ω i j ∂μ = a n * (1 : Matrix (Fin d) (Fin d) ℝ) i j ∧
      ∫ ω, triadicB c hc n ω i j ∂μ = b n * (1 : Matrix (Fin d) (Fin d) ℝ) i j)
    (ha : ∀ n, |a n| ≤ M) (hb : ∀ n, |b n| ≤ M) {ℓ k : ℕ} (hℓk : ℓ ≤ k) (hR : R < (3 : ℝ) ^ ℓ)
    (haℓ : a k ≤ a ℓ) (hbℓ : b k ≤ b ℓ) :
    coarseDeviation μ c hc a b k ≤ ENNReal.ofReal
      (6 * (2 * d * 3 ^ d * ((3 : ℝ) ^ (d * (k - ℓ)))⁻¹ * (2 * (2 * (d * M) ^ 2 + 2 * M ^ 2))) +
        3 * ((d * (d * (a ℓ - a k))) ^ ((2 : ℝ) / 3) * ((d * M) ^ (4 : ℝ)) ^ ((1 : ℝ) / 3)) +
        3 * ((d * (d * (b ℓ - b k))) ^ ((2 : ℝ) / 3) * ((d * M) ^ (4 : ℝ)) ^ ((1 : ℝ) / 3)) +
        3 * ((a ℓ - a k) ^ 2 + (b ℓ - b k) ^ 2)) := by
  classical
  have hcm' : Measurable c := measurable_pi_lambda _ hcm
  have hP : (4 : ℝ) ≤ momentExp d := le_trans (by norm_num) (le_momentExp d)
  have hmom1 : MomentBound μ c M 1 :=
    momentBound_of_isFiniteRangeLaw hcm hlaw (by norm_num) (by linarith)
  have hmom2 : MomentBound μ c M 2 :=
    momentBound_of_isFiniteRangeLaw hcm hlaw (by norm_num) (by linarith)
  have hmom4 : MomentBound μ c M 4 := momentBound_of_isFiniteRangeLaw hcm hlaw (by norm_num) hP
  have hM : 0 ≤ M := (abs_nonneg _).trans (ha 0)
  have hL : 1 ≤ 3 ^ k := Nat.one_le_pow _ _ (by norm_num)
  have hD2 := block_average_variance (k := k) hc hcm hlaw.1 hlaw.2.2.1 hab hR
  have hvℓ := coarseDeviation_le hc hcm hmom2 ha hb ℓ
  have hexA : ∫⁻ ω, ENNReal.ofReal ‖childAvgA (c ω) (hc ω) ℓ k - triadicA c hc k ω‖ ^ (2 : ℝ) ∂μ ≤
      ENNReal.ofReal (d * (d * (a ℓ - a k))) ^ ((2 : ℝ) / 3) *
        (ENNReal.ofReal (d * M) ^ (4 : ℝ)) ^ ((1 : ℝ) / 3) := by
    refine lintegral_sq_norm_sub_le (S := fun ω => childAvgA (c ω) (hc ω) ℓ k)
      (Y := fun ω => triadicA c hc k ω) (fun i j => measurable_childAvgA_apply hcm hc ℓ k i j)
      (fun i j => measurable_triadicA hcm' hc k i j) (fun ω => isSymm_childAvgA _ _ _ _)
      (fun ω => (coarseA_spec (c ω) 0 (3 ^ k) fun e _ => hc ω e).1)
      (fun ω p => coarseA_form_nonneg (c ω) 0 (3 ^ k) (fun e _ => hc ω e) p)
      (fun ω p => ?_) (fun i => integrable_childAvgA_apply hc hcm hmom1 ℓ k i i)
      (fun i => (integrable_coarse_entry hc hcm hmom1 0 i i).1) (s := a ℓ) (y := a k)
      (fun i => ?_) (fun i => ?_) (lintegral_norm_childAvg_rpow_le hc hcm hmom4 (by norm_num) ℓ k).1
    · rw [dotProduct_childAvgA_mulVec]
      exact dotProduct_coarseA_le_avg (c ω) (hc ω) hℓk p
    · have := integral_childAvgA_apply hc hcm hmom1 hlaw.1 ℓ k i i (hab ℓ i i).1
      simpa using this
    · simpa using (hab k i i).1
  have hexB : ∫⁻ ω, ENNReal.ofReal ‖childAvgB (c ω) (hc ω) ℓ k - triadicB c hc k ω‖ ^ (2 : ℝ) ∂μ ≤
      ENNReal.ofReal (d * (d * (b ℓ - b k))) ^ ((2 : ℝ) / 3) *
        (ENNReal.ofReal (d * M) ^ (4 : ℝ)) ^ ((1 : ℝ) / 3) := by
    refine lintegral_sq_norm_sub_le (S := fun ω => childAvgB (c ω) (hc ω) ℓ k)
      (Y := fun ω => triadicB c hc k ω) (fun i j => measurable_childAvgB_apply hcm hc ℓ k i j)
      (fun i j => measurable_triadicB hcm' hc k i j) (fun ω => isSymm_childAvgB _ _ _ _)
      (fun ω => (coarseB_spec (c ω) 0 (3 ^ k) fun e _ => hc ω e).1)
      (fun ω p => coarseB_form_nonneg (c ω) 0 (3 ^ k) (fun e _ => hc ω e) p)
      (fun ω p => ?_) (fun i => integrable_childAvgB_apply hc hcm hmom1 ℓ k i i)
      (fun i => (integrable_coarse_entry hc hcm hmom1 0 i i).2) (s := b ℓ) (y := b k)
      (fun i => ?_) (fun i => ?_) (lintegral_norm_childAvg_rpow_le hc hcm hmom4 (by norm_num) ℓ k).2
    · rw [dotProduct_childAvgB_mulVec]
      exact dotProduct_coarseB_le_avg (c ω) (hc ω) hℓk p
    · have := integral_childAvgB_apply hc hcm hmom1 hlaw.1 ℓ k i i (hab ℓ i i).2
      simpa using this
    · simpa using (hab k i i).2
  simp only [ENNReal.rpow_two] at hexA hexB
  -- measurability of the pieces
  have hTm : Measurable fun ω => ENNReal.ofReal (max
      ‖childAvgA (c ω) (hc ω) ℓ k - a ℓ • (1 : Matrix (Fin d) (Fin d) ℝ)‖
      ‖childAvgB (c ω) (hc ω) ℓ k - b ℓ • (1 : Matrix (Fin d) (Fin d) ℝ)‖) ^ 2 :=
    (ENNReal.measurable_ofReal.comp ((measurable_norm_of_measurable_entries fun i j =>
      (measurable_childAvgA_apply hcm hc ℓ k i j).sub_const _).max
      (measurable_norm_of_measurable_entries fun i j =>
        (measurable_childAvgB_apply hcm hc ℓ k i j).sub_const _))).pow_const 2
  have hUAm : Measurable fun ω =>
      ENNReal.ofReal ‖childAvgA (c ω) (hc ω) ℓ k - triadicA c hc k ω‖ ^ 2 :=
    (ENNReal.measurable_ofReal.comp (measurable_norm_of_measurable_entries fun i j =>
      (measurable_childAvgA_apply hcm hc ℓ k i j).sub
        (measurable_triadicA hcm' hc k i j))).pow_const 2
  have hUBm : Measurable fun ω =>
      ENNReal.ofReal ‖childAvgB (c ω) (hc ω) ℓ k - triadicB c hc k ω‖ ^ 2 :=
    (ENNReal.measurable_ofReal.comp (measurable_norm_of_measurable_entries fun i j =>
      (measurable_childAvgB_apply hcm hc ℓ k i j).sub
        (measurable_triadicB hcm' hc k i j))).pow_const 2
  have hα : 0 ≤ a ℓ - a k := sub_nonneg.2 haℓ
  have hβ : 0 ≤ b ℓ - b k := sub_nonneg.2 hbℓ
  have hC0 : 0 ≤ 3 * ((a ℓ - a k) ^ 2 + (b ℓ - b k) ^ 2) := by positivity
  have hpt := fun ω => ofReal_max_norm_sq_le (SA := childAvgA (c ω) (hc ω) ℓ k)
    (YA := triadicA c hc k ω) (SB := childAvgB (c ω) (hc ω) ℓ k) (YB := triadicB c hc k ω)
    haℓ hbℓ
  have hxA : 0 ≤ (d : ℝ) * (d * (a ℓ - a k)) := by positivity
  have hxB : 0 ≤ (d : ℝ) * (d * (b ℓ - b k)) := by positivity
  have hdM : 0 ≤ (d : ℝ) * M := by positivity
  have hQ : 0 ≤ ((d : ℝ) * M) ^ (4 : ℝ) := Real.rpow_nonneg hdM _
  have hc₁ : 0 ≤ 2 * (d : ℝ) * 3 ^ d * ((3 : ℝ) ^ (d * (k - ℓ)))⁻¹ := by positivity
  have hCv : 0 ≤ 2 * (2 * ((d : ℝ) * M) ^ 2 + 2 * M ^ 2) := by positivity
  have hXA := ofReal_rpow_two_thirds_mul_eq hxA hdM
  have hXB := ofReal_rpow_two_thirds_mul_eq hxB hdM
  have e6 : ∀ x : ℝ, 0 ≤ x → ENNReal.ofReal (6 * x) = 6 * ENNReal.ofReal x := fun x _ => by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  have e3 : ∀ x : ℝ, 0 ≤ x → ENNReal.ofReal (3 * x) = 3 * ENNReal.ofReal x := fun x _ => by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  have hT : ∫⁻ ω, ENNReal.ofReal (max
        ‖childAvgA (c ω) (hc ω) ℓ k - a ℓ • (1 : Matrix (Fin d) (Fin d) ℝ)‖
        ‖childAvgB (c ω) (hc ω) ℓ k - b ℓ • (1 : Matrix (Fin d) (Fin d) ℝ)‖) ^ 2 ∂μ ≤
      ENNReal.ofReal (2 * d * 3 ^ d * ((3 : ℝ) ^ (d * (k - ℓ)))⁻¹ *
        (2 * (2 * (d * M) ^ 2 + 2 * M ^ 2))) := by
    rw [ENNReal.ofReal_mul hc₁]
    exact hD2.trans (mul_le_mul_right hvℓ _)
  calc coarseDeviation μ c hc a b k
      ≤ ∫⁻ ω, (6 * ENNReal.ofReal (max
        ‖childAvgA (c ω) (hc ω) ℓ k - a ℓ • (1 : Matrix (Fin d) (Fin d) ℝ)‖
        ‖childAvgB (c ω) (hc ω) ℓ k - b ℓ • (1 : Matrix (Fin d) (Fin d) ℝ)‖) ^ 2 +
      3 * ENNReal.ofReal ‖childAvgA (c ω) (hc ω) ℓ k - triadicA c hc k ω‖ ^ 2 +
      3 * ENNReal.ofReal ‖childAvgB (c ω) (hc ω) ℓ k - triadicB c hc k ω‖ ^ 2 +
      ENNReal.ofReal (3 * ((a ℓ - a k) ^ 2 + (b ℓ - b k) ^ 2))) ∂μ := lintegral_mono hpt
    _ = 6 * ∫⁻ ω, ENNReal.ofReal (max
        ‖childAvgA (c ω) (hc ω) ℓ k - a ℓ • (1 : Matrix (Fin d) (Fin d) ℝ)‖
        ‖childAvgB (c ω) (hc ω) ℓ k - b ℓ • (1 : Matrix (Fin d) (Fin d) ℝ)‖) ^ 2 ∂μ +
      3 * ∫⁻ ω, ENNReal.ofReal ‖childAvgA (c ω) (hc ω) ℓ k - triadicA c hc k ω‖ ^ 2 ∂μ +
      3 * ∫⁻ ω, ENNReal.ofReal ‖childAvgB (c ω) (hc ω) ℓ k - triadicB c hc k ω‖ ^ 2 ∂μ +
      ENNReal.ofReal (3 * ((a ℓ - a k) ^ 2 + (b ℓ - b k) ^ 2)) :=
        lintegral_six_add_three_add_three_add_const hTm hUAm hUBm _
    _ ≤ 6 * ENNReal.ofReal (2 * d * 3 ^ d * ((3 : ℝ) ^ (d * (k - ℓ)))⁻¹ *
        (2 * (2 * (d * M) ^ 2 + 2 * M ^ 2))) +
      3 * (ENNReal.ofReal (d * (d * (a ℓ - a k))) ^ ((2 : ℝ) / 3) *
        (ENNReal.ofReal (d * M) ^ (4 : ℝ)) ^ ((1 : ℝ) / 3)) +
      3 * (ENNReal.ofReal (d * (d * (b ℓ - b k))) ^ ((2 : ℝ) / 3) *
        (ENNReal.ofReal (d * M) ^ (4 : ℝ)) ^ ((1 : ℝ) / 3)) +
      ENNReal.ofReal (3 * ((a ℓ - a k) ^ 2 + (b ℓ - b k) ^ 2)) := by
        gcongr
    _ = _ := by
        have hXA0 : 0 ≤ (d * (d * (a ℓ - a k))) ^ ((2 : ℝ) / 3) *
            ((d * M) ^ (4 : ℝ)) ^ ((1 : ℝ) / 3) :=
          mul_nonneg (Real.rpow_nonneg hxA _) (Real.rpow_nonneg hQ _)
        have hXB0 : 0 ≤ (d * (d * (b ℓ - b k))) ^ ((2 : ℝ) / 3) *
            ((d * M) ^ (4 : ℝ)) ^ ((1 : ℝ) / 3) :=
          mul_nonneg (Real.rpow_nonneg hxB _) (Real.rpow_nonneg hQ _)
        rw [hXA, hXB, ENNReal.ofReal_add (by positivity) hC0,
          ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity), e6 _ (by positivity), e3 _ hXA0,
          e3 _ hXB0]

/-- If `0 ≤ x ≤ m δ` then `x^{2/3} ≤ m^{2/3} δ^{2/3}`. -/
theorem rpow_two_thirds_le_of_le_mul {x m δ : ℝ} (hx : 0 ≤ x) (hm : 0 ≤ m) (hδ : 0 ≤ δ)
    (h : x ≤ m * δ) : x ^ ((2 : ℝ) / 3) ≤ m ^ ((2 : ℝ) / 3) * δ ^ ((2 : ℝ) / 3) := by
  rw [← Real.mul_rpow hm hδ]
  exact Real.rpow_le_rpow hx h (by norm_num)

/-- If `0 ≤ x ≤ m` and `m ≥ 1` then `x² ≤ m² x^{2/3}`. -/
theorem sq_le_mul_rpow_two_thirds {x m : ℝ} (hx : 0 ≤ x) (hxm : x ≤ m) (hm : 1 ≤ m) :
    x ^ 2 ≤ m ^ 2 * x ^ ((2 : ℝ) / 3) := by
  have h1 : x ^ 2 = x ^ ((2 : ℝ) / 3) * x ^ ((4 : ℝ) / 3) := by
    rw [← Real.rpow_add' hx (by norm_num)]
    norm_num
  have h2 : x ^ ((4 : ℝ) / 3) ≤ m ^ 2 :=
    calc x ^ ((4 : ℝ) / 3) ≤ m ^ ((4 : ℝ) / 3) := Real.rpow_le_rpow hx hxm (by norm_num)
      _ ≤ m ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hm (by norm_num)
      _ = m ^ 2 := Real.rpow_two m
  rw [h1, mul_comm]
  exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hx _)

/-- **The arithmetic of the variance bound.** With `α, β ≤ M² δ`, `δ ≤ M`, `M ≥ 1`, the bound of
`coarseDeviation_le_gap_bound` is at most a constant of `(d, M)` times `u + δ^{2/3}`. -/
theorem gap_bound_le_const_mul {M : ℝ} (hM : 1 ≤ M) {u α β δ : ℝ} (hu : 0 ≤ u) (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (hαδ : α ≤ M ^ 2 * δ) (hβδ : β ≤ M ^ 2 * δ) (hδM : δ ≤ M) :
    6 * (2 * d * 3 ^ d * u * (2 * (2 * (d * M) ^ 2 + 2 * M ^ 2))) +
        3 * ((d * (d * α)) ^ ((2 : ℝ) / 3) * ((d * M) ^ (4 : ℝ)) ^ ((1 : ℝ) / 3)) +
        3 * ((d * (d * β)) ^ ((2 : ℝ) / 3) * ((d * M) ^ (4 : ℝ)) ^ ((1 : ℝ) / 3)) +
        3 * (α ^ 2 + β ^ 2) ≤
      (6 * (2 * d * 3 ^ d * (2 * (2 * (d * M) ^ 2 + 2 * M ^ 2))) +
        6 * ((d * (d * M ^ 2)) ^ ((2 : ℝ) / 3) * ((d * M) ^ (4 : ℝ)) ^ ((1 : ℝ) / 3)) +
        6 * M ^ 6) * (u + δ ^ ((2 : ℝ) / 3)) := by
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hM0 : 0 ≤ M := by linarith
  have hQ3 : 0 ≤ ((d * M) ^ (4 : ℝ)) ^ ((1 : ℝ) / 3) :=
    Real.rpow_nonneg (Real.rpow_nonneg (mul_nonneg hd0 hM0) _) _
  have hK2 : 0 ≤ (d * (d * M ^ 2)) ^ ((2 : ℝ) / 3) :=
    Real.rpow_nonneg (mul_nonneg hd0 (mul_nonneg hd0 (sq_nonneg M))) _
  have hr : 0 ≤ δ ^ ((2 : ℝ) / 3) := Real.rpow_nonneg hδ _
  have hc₁ : 0 ≤ 6 * (2 * (d : ℝ) * 3 ^ d * (2 * (2 * (d * M) ^ 2 + 2 * M ^ 2))) := by positivity
  have hA : (d * (d * α)) ^ ((2 : ℝ) / 3) ≤ (d * (d * M ^ 2)) ^ ((2 : ℝ) / 3) * δ ^ ((2 : ℝ) / 3) :=
    rpow_two_thirds_le_of_le_mul (mul_nonneg hd0 (mul_nonneg hd0 hα))
      (mul_nonneg hd0 (mul_nonneg hd0 (sq_nonneg M))) hδ (by nlinarith [mul_nonneg hd0 hd0])
  have hB : (d * (d * β)) ^ ((2 : ℝ) / 3) ≤ (d * (d * M ^ 2)) ^ ((2 : ℝ) / 3) * δ ^ ((2 : ℝ) / 3) :=
    rpow_two_thirds_le_of_le_mul (mul_nonneg hd0 (mul_nonneg hd0 hβ))
      (mul_nonneg hd0 (mul_nonneg hd0 (sq_nonneg M))) hδ (by nlinarith [mul_nonneg hd0 hd0])
  have hδ2 := sq_le_mul_rpow_two_thirds hδ hδM hM
  have hα2 : α ^ 2 ≤ (M ^ 2 * δ) ^ 2 := pow_le_pow_left₀ hα hαδ 2
  have hβ2 : β ^ 2 ≤ (M ^ 2 * δ) ^ 2 := pow_le_pow_left₀ hβ hβδ 2
  have hsq : α ^ 2 + β ^ 2 ≤ 2 * M ^ 6 * δ ^ ((2 : ℝ) / 3) := by
    have : (M ^ 2 * δ) ^ 2 ≤ M ^ 4 * (M ^ 2 * δ ^ ((2 : ℝ) / 3)) := by
      rw [mul_pow]
      have h4 : (0 : ℝ) ≤ M ^ 4 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hδ2 h4]
    nlinarith
  have hXA : (d * (d * α)) ^ ((2 : ℝ) / 3) * ((d * M) ^ (4 : ℝ)) ^ ((1 : ℝ) / 3) ≤
      (d * (d * M ^ 2)) ^ ((2 : ℝ) / 3) * ((d * M) ^ (4 : ℝ)) ^ ((1 : ℝ) / 3) *
        δ ^ ((2 : ℝ) / 3) := by
    calc _ ≤ ((d * (d * M ^ 2)) ^ ((2 : ℝ) / 3) * δ ^ ((2 : ℝ) / 3)) *
          ((d * M) ^ (4 : ℝ)) ^ ((1 : ℝ) / 3) := mul_le_mul_of_nonneg_right hA hQ3
      _ = _ := by ring
  have hXB : (d * (d * β)) ^ ((2 : ℝ) / 3) * ((d * M) ^ (4 : ℝ)) ^ ((1 : ℝ) / 3) ≤
      (d * (d * M ^ 2)) ^ ((2 : ℝ) / 3) * ((d * M) ^ (4 : ℝ)) ^ ((1 : ℝ) / 3) *
        δ ^ ((2 : ℝ) / 3) := by
    calc _ ≤ ((d * (d * M ^ 2)) ^ ((2 : ℝ) / 3) * δ ^ ((2 : ℝ) / 3)) *
          ((d * M) ^ (4 : ℝ)) ^ ((1 : ℝ) / 3) := mul_le_mul_of_nonneg_right hB hQ3
      _ = _ := by ring
  have hP : 0 ≤ (d * (d * M ^ 2)) ^ ((2 : ℝ) / 3) * ((d * M) ^ (4 : ℝ)) ^ ((1 : ℝ) / 3) :=
    mul_nonneg hK2 hQ3
  have hM6 : (0 : ℝ) ≤ M ^ 6 := by positivity
  nlinarith [mul_nonneg hc₁ hr, mul_nonneg hP hu, mul_nonneg hM6 hu, mul_nonneg hP hr,
    mul_nonneg hM6 hr]

/-- **The variance bound `(e:FR-var)` of `p:finite-range`**, for `d ≥ 1`,
`M ≥ 1`: there is `K(d, M)` such that, for a finite-range law with scalar means `a_n, b_n ∈
[M⁻¹, M]`, `b_n⁻¹ ≤ a_n`, decreasing, and `3^ℓ > R`, `ℓ ≤ k`:
`v_k ≤ K (3^{-d(k-ℓ)} + (δ_ℓ - δ_k)^{2/3})`, `δ = a - b⁻¹`.
Route: `Z = S_{k,ℓ} - X_k ⪰ 0` (`dotProduct_coarseA_le_avg`, `dotProduct_coarseB_le_avg`),
`‖Z‖ ≤ tr Z`, `E tr Z = d((a_ℓ - a_k) + (b_ℓ - b_k)) ≤ C(M)(δ_ℓ - δ_k)` since
`b_ℓ - b_k ≤ M²(b_k⁻¹ - b_ℓ⁻¹)`; `X_k - X̄_k = (S - X̄_ℓ) - (Z - EZ)`;
`E‖Z‖² ≤ (E‖Z‖)^{2/3} (E‖Z‖⁴)^{1/3}` (Hölder) with `E‖Z‖⁴ ≤ E‖S‖⁴ ≤ (dM)⁴`
(`lintegral_norm_coarse_pow_le`, `q = 4 ≤ P`); the variance of `S` is bounded by
`block_average_variance` and `v_ℓ ≤ C(M)` (`coarseDeviation_le`). -/
theorem variance_bound_var (hd : 1 ≤ d) (M : ℝ) (hM : 1 ≤ M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {R : ℝ}, 0 ≤ R → ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] (c : Ω → Edge d → ℝ) (hc : ∀ ω e, 0 < c ω e),
      (∀ e, Measurable fun ω => c ω e) → IsFiniteRangeLaw d M R μ c → ∀ a b : ℕ → ℝ,
      (∀ n i j, ∫ ω, triadicA c hc n ω i j ∂μ = a n * (1 : Matrix (Fin d) (Fin d) ℝ) i j ∧
        ∫ ω, triadicB c hc n ω i j ∂μ = b n * (1 : Matrix (Fin d) (Fin d) ℝ) i j) →
      (∀ n, M⁻¹ ≤ a n ∧ a n ≤ M ∧ M⁻¹ ≤ b n ∧ b n ≤ M ∧ (b n)⁻¹ ≤ a n) →
      Antitone a → Antitone b → ∀ ℓ k : ℕ, ℓ ≤ k → R < (3 : ℝ) ^ ℓ →
        coarseDeviation μ c hc a b k ≤ ENNReal.ofReal (K * ((3 : ℝ) ^ (-((d : ℝ) * ((k : ℝ) - ℓ))) +
          (a ℓ - (b ℓ)⁻¹ - (a k - (b k)⁻¹)) ^ ((2 : ℝ) / 3))) := by
  refine ⟨6 * (2 * d * 3 ^ d * (2 * (2 * (d * M) ^ 2 + 2 * M ^ 2))) +
      6 * ((d * (d * M ^ 2)) ^ ((2 : ℝ) / 3) * ((d * M) ^ (4 : ℝ)) ^ ((1 : ℝ) / 3)) +
      6 * M ^ 6, by positivity, ?_⟩
  intro R _ Ω _ μ _ c hc hcm hlaw a b hab hbd haA hbA ℓ k hℓk hRℓ
  have hM0 : 0 < M := by linarith
  have hMi : 0 < M⁻¹ := inv_pos.2 hM0
  have ha : ∀ n, |a n| ≤ M := fun n =>
    abs_le.2 ⟨by linarith [(hbd n).1], (hbd n).2.1⟩
  have hb : ∀ n, |b n| ≤ M := fun n =>
    abs_le.2 ⟨by linarith [(hbd n).2.2.1], (hbd n).2.2.2.1⟩
  have haℓ : a k ≤ a ℓ := haA hℓk
  have hbℓ : b k ≤ b ℓ := hbA hℓk
  have hmain := coarseDeviation_le_gap_bound hc hcm hlaw hab ha hb hℓk hRℓ haℓ hbℓ
  have hbk : 0 < b k := lt_of_lt_of_le hMi (hbd k).2.2.1
  have hbl : 0 < b ℓ := lt_of_lt_of_le hMi (hbd ℓ).2.2.1
  have hγ : 0 ≤ (b k)⁻¹ - (b ℓ)⁻¹ := sub_nonneg.2 (inv_anti₀ hbk hbℓ)
  have hα : 0 ≤ a ℓ - a k := sub_nonneg.2 haℓ
  have hβ : 0 ≤ b ℓ - b k := sub_nonneg.2 hbℓ
  have hδeq : a ℓ - (b ℓ)⁻¹ - (a k - (b k)⁻¹) = (a ℓ - a k) + ((b k)⁻¹ - (b ℓ)⁻¹) := by ring
  have hδ : 0 ≤ a ℓ - (b ℓ)⁻¹ - (a k - (b k)⁻¹) := by rw [hδeq]; positivity
  have hM2 : 1 ≤ M ^ 2 := one_le_pow₀ hM
  have hαδ : a ℓ - a k ≤ M ^ 2 * (a ℓ - (b ℓ)⁻¹ - (a k - (b k)⁻¹)) := by
    rw [hδeq]
    nlinarith
  have hβγ : b ℓ - b k = b ℓ * b k * ((b k)⁻¹ - (b ℓ)⁻¹) := by
    field_simp
  have hβδ : b ℓ - b k ≤ M ^ 2 * (a ℓ - (b ℓ)⁻¹ - (a k - (b k)⁻¹)) := by
    have h1 : b ℓ * b k ≤ M ^ 2 := by
      nlinarith [(hbd ℓ).2.2.2.1, (hbd k).2.2.2.1]
    rw [hβγ, hδeq]
    nlinarith [mul_le_mul_of_nonneg_right h1 hγ]
  have hδM : a ℓ - (b ℓ)⁻¹ - (a k - (b k)⁻¹) ≤ M := by
    have h1 : 0 < (b ℓ)⁻¹ := inv_pos.2 hbl
    have h2 : (b k)⁻¹ ≤ a k := (hbd k).2.2.2.2
    linarith [(hbd ℓ).2.1]
  have hu : 0 ≤ ((3 : ℝ) ^ (d * (k - ℓ)))⁻¹ := by positivity
  have hgap := gap_bound_le_const_mul (d := d) hM hu hα hβ hδ hαδ hβδ hδM
  have hexp : (3 : ℝ) ^ (-((d : ℝ) * ((k : ℝ) - ℓ))) = ((3 : ℝ) ^ (d * (k - ℓ)))⁻¹ := by
    have h : (d : ℝ) * ((k : ℝ) - ℓ) = ((d * (k - ℓ) : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub hℓk]
      ring
    rw [h, Real.rpow_neg (by norm_num), Real.rpow_natCast]
  rw [hexp]
  exact hmain.trans (ENNReal.ofReal_le_ofReal hgap)

end LatticeHC

end
