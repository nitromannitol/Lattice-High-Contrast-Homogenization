import LatticeHC.Model
import LatticeHC.Support.AppendixA.AntitoneMeans
import LatticeHC.Support.AppendixA.BlockAverageVariance
import LatticeHC.Support.AppendixA.CoarseComparison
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
import LatticeHC.Support.AppendixA.EffectiveConductivityProvider
import LatticeHC.Support.AppendixA.EffectivePositive
import LatticeHC.Support.AppendixA.EffectiveUpper
import LatticeHC.Support.AppendixA.ExpectedCubeForms
import LatticeHC.Support.AppendixA.FaceWeight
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

/-!
# The variance bound in terms of the squared gap

The variance bound (e:FR-fluct) of `p:finite-range`: `v_k ≤ K(δ_ℓ² +
3^{−d(k−ℓ)})` for a finite-range law and `3^ℓ > R`. The sandwich of `𝐗_{□_k}` between the children's
average and its dual bounds `‖𝐗_{□_k} − 𝐗̄_ℓ‖` by the fluctuation of the average plus `δ_ℓ`, and the
concentration of block averages bounds that fluctuation.
-/

universe u

open MeasureTheory ProbabilityTheory Filter Topology LatticeProb Matrix
open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- The quadratic form of the average `S_A` over the children is the average of the forms. -/
theorem dotProduct_childAvgA_mulVec (c : Edge d → ℝ) (hc : ∀ e, 0 < c e) (ℓ k : ℕ)
    (p : Fin d → ℝ) :
    p ⬝ᵥ (childAvgA c hc ℓ k *ᵥ p) = ((3 : ℝ) ^ (d * (k - ℓ)))⁻¹ *
      ∑ y ∈ Fintype.piFinset fun _ : Fin d => Finset.range (3 ^ (k - ℓ)),
        p ⬝ᵥ (coarseA c (fun i => (3 ^ ℓ * y i : ℤ)) (3 ^ ℓ) (fun e _ => hc e) *ᵥ p) := by
  unfold childAvgA
  rw [Matrix.smul_mulVec, dotProduct_smul, Matrix.sum_mulVec, dotProduct_sum, smul_eq_mul]

/-- The quadratic form of the average `S_B` over the children is the average of the forms. -/
theorem dotProduct_childAvgB_mulVec (c : Edge d → ℝ) (hc : ∀ e, 0 < c e) (ℓ k : ℕ)
    (q : Fin d → ℝ) :
    q ⬝ᵥ (childAvgB c hc ℓ k *ᵥ q) = ((3 : ℝ) ^ (d * (k - ℓ)))⁻¹ *
      ∑ y ∈ Fintype.piFinset fun _ : Fin d => Finset.range (3 ^ (k - ℓ)),
        q ⬝ᵥ (coarseB c (fun i => (3 ^ ℓ * y i : ℤ)) (3 ^ ℓ) (fun e _ => hc e) *ᵥ q) := by
  unfold childAvgB
  rw [Matrix.smul_mulVec, dotProduct_smul, Matrix.sum_mulVec, dotProduct_sum, smul_eq_mul]

/-- A scalar matrix `t • 1` has operator norm at most `|t|`. -/
theorem norm_smul_one_le_abs (t : ℝ) : ‖t • (1 : Matrix (Fin d) (Fin d) ℝ)‖ ≤ |t| := by
  rw [norm_smul, Real.norm_eq_abs]
  calc |t| * ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖ ≤ |t| * 1 :=
        mul_le_mul_of_nonneg_left norm_one_matrix_le (abs_nonneg t)
    _ = |t| := mul_one _

/-- Changing the centre of a matrix from `x • 1` to `y • 1` costs at most `|x - y|` in operator
norm. -/
theorem norm_sub_smul_one_le_add_abs (X : Matrix (Fin d) (Fin d) ℝ) (x y : ℝ) :
    ‖X - y • (1 : Matrix (Fin d) (Fin d) ℝ)‖ ≤ ‖X - x • (1 : Matrix (Fin d) (Fin d) ℝ)‖ +
      |x - y| := by
  have h : X - y • (1 : Matrix (Fin d) (Fin d) ℝ) =
      (X - x • (1 : Matrix (Fin d) (Fin d) ℝ)) + (x - y) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [sub_smul]
    abel
  rw [h]
  exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_smul_one_le_abs _))

/-- **The means at two scales are close.** If the means `a, b` are antitone with `b⁻¹ ≤ a` and
values in `[M⁻¹, M]`, then for `ℓ ≤ k`: `0 ≤ a_ℓ - a_k ≤ a_ℓ - b_ℓ⁻¹` and
`0 ≤ b_ℓ - b_k ≤ M² (a_ℓ - b_ℓ⁻¹)`. -/
theorem mean_gaps_of_antitone {M aℓ bℓ ak bk : ℝ} (hM : 1 ≤ M) (haℓ : M⁻¹ ≤ aℓ ∧ aℓ ≤ M)
    (hbℓ : M⁻¹ ≤ bℓ ∧ bℓ ≤ M) (hbaℓ : bℓ⁻¹ ≤ aℓ) (hak : M⁻¹ ≤ ak) (hbk : M⁻¹ ≤ bk)
    (hbak : bk⁻¹ ≤ ak) (hakℓ : ak ≤ aℓ) (hbkℓ : bk ≤ bℓ) :
    0 ≤ aℓ - ak ∧ aℓ - ak ≤ aℓ - bℓ⁻¹ ∧ 0 ≤ bℓ - bk ∧ bℓ - bk ≤ M ^ 2 * (aℓ - bℓ⁻¹) := by
  have hM0 : 0 < M := by linarith
  have hM' : 0 < M⁻¹ := inv_pos.2 hM0
  have haℓ0 : 0 < aℓ := lt_of_lt_of_le hM' haℓ.1
  have hbℓ0 : 0 < bℓ := lt_of_lt_of_le hM' hbℓ.1
  have hak0 : 0 < ak := lt_of_lt_of_le hM' hak
  have hbk0 : 0 < bk := lt_of_lt_of_le hM' hbk
  have h1 : bℓ⁻¹ ≤ bk⁻¹ := inv_anti₀ hbk0 hbkℓ
  have h2 : aℓ⁻¹ ≤ bk := by
    have h3 : aℓ⁻¹ ≤ ak⁻¹ := inv_anti₀ hak0 hakℓ
    have h4 : ak⁻¹ ≤ bk := (inv_le_comm₀ hak0 hbk0).2 hbak
    linarith
  have hg : 0 ≤ aℓ - bℓ⁻¹ := by linarith
  have hba : bℓ - aℓ⁻¹ ≤ M ^ 2 * (aℓ - bℓ⁻¹) := by
    have e : bℓ - aℓ⁻¹ = bℓ * aℓ⁻¹ * (aℓ - bℓ⁻¹) := by
      have := haℓ0.ne'
      have := hbℓ0.ne'
      field_simp
    have h5 : bℓ * aℓ⁻¹ ≤ M * M := by
      have ha' : aℓ⁻¹ ≤ M := by rw [inv_le_comm₀ haℓ0 hM0]; exact haℓ.1
      exact mul_le_mul hbℓ.2 ha' (inv_nonneg.2 haℓ0.le) hM0.le
    rw [e, sq]
    exact mul_le_mul_of_nonneg_right h5 hg
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- **The deterministic bound of `variance_bound_fluct`.** For `ℓ ≤ k`, the distance of
`(A_{□_k}, B_{□_k})` to the scalar means `(a_k, b_k)` at scale `k` is at most `4 M²` times the
distance of the averages `(S_A, S_B)` over the children to the means `(a_ℓ, b_ℓ)` at scale `ℓ`,
plus `3 M² (a_ℓ - b_ℓ⁻¹)`. -/
theorem max_opNorm_coarse_sub_le {M : ℝ} (hM : 1 ≤ M) (c : Edge d → ℝ) (hc : ∀ e, 0 < c e)
    {ℓ k : ℕ} (hℓk : ℓ ≤ k) {aℓ bℓ ak bk : ℝ} (haℓ : M⁻¹ ≤ aℓ ∧ aℓ ≤ M)
    (hbℓ : M⁻¹ ≤ bℓ ∧ bℓ ≤ M) (hbaℓ : bℓ⁻¹ ≤ aℓ) (hak : M⁻¹ ≤ ak) (hbk : M⁻¹ ≤ bk)
    (hbak : bk⁻¹ ≤ ak) (hakℓ : ak ≤ aℓ) (hbkℓ : bk ≤ bℓ) :
    max ‖coarseA c 0 (3 ^ k) (fun e _ => hc e) - ak • (1 : Matrix (Fin d) (Fin d) ℝ)‖
        ‖coarseB c 0 (3 ^ k) (fun e _ => hc e) - bk • (1 : Matrix (Fin d) (Fin d) ℝ)‖ ≤
      4 * M ^ 2 * max ‖childAvgA c hc ℓ k - aℓ • (1 : Matrix (Fin d) (Fin d) ℝ)‖
        ‖childAvgB c hc ℓ k - bℓ • (1 : Matrix (Fin d) (Fin d) ℝ)‖ +
        3 * M ^ 2 * (aℓ - bℓ⁻¹) := by
  have hL : 1 ≤ 3 ^ k := Nat.one_le_pow _ _ (by norm_num)
  obtain ⟨hg1, hg2, hg3, hg4⟩ := mean_gaps_of_antitone hM haℓ hbℓ hbaℓ hak hbk hbak hakℓ hbkℓ
  have hD1 := opNorm_sub_le_of_sandwich hM (coarseA_spec c 0 (3 ^ k) (fun e _ => hc e)).1
    (coarseB_spec c 0 (3 ^ k) (fun e _ => hc e)).1
    (fun p => by
      rw [dotProduct_childAvgA_mulVec]
      exact dotProduct_coarseA_le_avg c hc hℓk p)
    (fun q => by
      rw [dotProduct_childAvgB_mulVec]
      exact dotProduct_coarseB_le_avg c hc hℓk q)
    (fun p q => two_mul_dotProduct_le_coarse c 0 hL (fun e _ => hc e) p q) haℓ hbℓ hbaℓ
  have hεA := le_max_left ‖childAvgA c hc ℓ k - aℓ • (1 : Matrix (Fin d) (Fin d) ℝ)‖
    ‖childAvgB c hc ℓ k - bℓ • (1 : Matrix (Fin d) (Fin d) ℝ)‖
  have hεB := le_max_right ‖childAvgA c hc ℓ k - aℓ • (1 : Matrix (Fin d) (Fin d) ℝ)‖
    ‖childAvgB c hc ℓ k - bℓ • (1 : Matrix (Fin d) (Fin d) ℝ)‖
  set G := max ‖childAvgA c hc ℓ k - aℓ • (1 : Matrix (Fin d) (Fin d) ℝ)‖
    ‖childAvgB c hc ℓ k - bℓ • (1 : Matrix (Fin d) (Fin d) ℝ)‖ with hG
  have hM2 : 1 ≤ M ^ 2 := one_le_pow₀ hM
  have hM20 : 0 ≤ M ^ 2 := by linarith
  have hg0 : 0 ≤ aℓ - bℓ⁻¹ := by linarith
  have hA1 := norm_sub_smul_one_le_add_abs
    (coarseA c 0 (3 ^ k) (fun e _ => hc e)) aℓ ak
  have hB1 := norm_sub_smul_one_le_add_abs
    (coarseB c 0 (3 ^ k) (fun e _ => hc e)) bℓ bk
  rw [abs_of_nonneg hg1] at hA1
  rw [abs_of_nonneg hg3] at hB1
  have hMg : aℓ - bℓ⁻¹ ≤ M ^ 2 * (aℓ - bℓ⁻¹) := le_mul_of_one_le_left hg0 hM2
  have hD1' : max ‖coarseA c 0 (3 ^ k) (fun e _ => hc e) - aℓ • (1 : Matrix (Fin d) (Fin d) ℝ)‖
      ‖coarseB c 0 (3 ^ k) (fun e _ => hc e) - bℓ • (1 : Matrix (Fin d) (Fin d) ℝ)‖ ≤
      4 * M ^ 2 * G + 2 * M ^ 2 * (aℓ - bℓ⁻¹) := by
    refine hD1.trans ?_
    nlinarith [mul_le_mul_of_nonneg_left hεA hM20, mul_le_mul_of_nonneg_left hεB hM20]
  have hA2 := (le_max_left _ _).trans hD1'
  have hB2 := (le_max_right _ _).trans hD1'
  refine max_le ?_ ?_
  · linarith
  · linarith

/-- **The variance bound `(e:FR-fluct)` of `p:finite-range`**, not
normalized, with a constant depending on `M`: same hypotheses as `variance_bound_var` and
`v_k ≤ K (δ_ℓ² + 3^{-d(k-ℓ)})`. Route: `opNorm_sub_le_of_sandwich` with `S_A, S_B` (the
averages over the children; `A_k ⪯ S_A`, `B_k ⪯ S_B` by `dotProduct_coarseA_le_avg`,
`dotProduct_coarseB_le_avg`, duality `two_mul_dotProduct_le_coarse`, positivity
`coarseA_form_pos`, `coarseB_form_pos`) gives
`‖X_k - X̄_ℓ‖ ≤ C(M)(‖S - X̄_ℓ‖ + δ_ℓ)`; then `‖X̄_ℓ - X̄_k‖ ≤ C(M) δ_ℓ`, `block_average_variance`
for `E‖S - X̄_ℓ‖²`, and `v_ℓ ≤ C(M)` (`coarseDeviation_le`). -/
theorem variance_bound_fluct (hd : 1 ≤ d) (M : ℝ) (hM : 1 ≤ M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {R : ℝ}, 0 ≤ R → ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] (c : Ω → Edge d → ℝ) (hc : ∀ ω e, 0 < c ω e),
      (∀ e, Measurable fun ω => c ω e) → IsFiniteRangeLaw d M R μ c → ∀ a b : ℕ → ℝ,
      (∀ n i j, ∫ ω, triadicA c hc n ω i j ∂μ = a n * (1 : Matrix (Fin d) (Fin d) ℝ) i j ∧
        ∫ ω, triadicB c hc n ω i j ∂μ = b n * (1 : Matrix (Fin d) (Fin d) ℝ) i j) →
      (∀ n, M⁻¹ ≤ a n ∧ a n ≤ M ∧ M⁻¹ ≤ b n ∧ b n ≤ M ∧ (b n)⁻¹ ≤ a n) →
      Antitone a → Antitone b → ∀ ℓ k : ℕ, ℓ ≤ k → R < (3 : ℝ) ^ ℓ →
        coarseDeviation μ c hc a b k ≤ ENNReal.ofReal (K * ((a ℓ - (b ℓ)⁻¹) ^ 2 +
          (3 : ℝ) ^ (-((d : ℝ) * ((k : ℝ) - ℓ))))) := by
  refine ⟨64 * M ^ 4 * d * 3 ^ d * (2 * (2 * (d * M) ^ 2 + 2 * M ^ 2)) + 18 * M ^ 4,
    by positivity, ?_⟩
  intro R hR0 Ω _ μ _ c hc hcm hfr a b hmean hbd hant hbnt ℓ k hℓk hRℓ
  have hM0 : 0 < M := by linarith
  have hapos : ∀ n, 0 < a n := fun n => lt_of_lt_of_le (inv_pos.2 hM0) (hbd n).1
  have hbpos : ∀ n, 0 < b n := fun n => lt_of_lt_of_le (inv_pos.2 hM0) (hbd n).2.2.1
  have hmom : MomentBound μ c M 2 := by
    exact momentBound_of_isFiniteRangeLaw hcm hfr (by norm_num)
      (le_trans (by norm_num) (le_momentExp d))
  have hv := coarseDeviation_le hc hcm hmom
    (fun n => by rw [abs_of_pos (hapos n)]; exact (hbd n).2.1)
    (fun n => by rw [abs_of_pos (hbpos n)]; exact (hbd n).2.2.2.1) ℓ
  have hD2 := block_average_variance (k := k) hc hcm hfr.1 hfr.2.2.1 hmean hRℓ
  set δ : ℝ := a ℓ - (b ℓ)⁻¹ with hδ
  have hδ0 : 0 ≤ δ := by have := (hbd ℓ).2.2.2.2; linarith
  set N : ℝ := ((3 : ℝ) ^ (d * (k - ℓ)))⁻¹ with hN
  have hN0 : 0 ≤ N := by positivity
  have hrpow : (3 : ℝ) ^ (-((d : ℝ) * ((k : ℝ) - ℓ))) = N := by
    rw [Real.rpow_neg (by norm_num), ← Nat.cast_sub hℓk, ← Nat.cast_mul, Real.rpow_natCast]
  have hpt : ∀ ω, ENNReal.ofReal (max ‖triadicA c hc k ω - a k • (1 : Matrix (Fin d) (Fin d) ℝ)‖
      ‖triadicB c hc k ω - b k • (1 : Matrix (Fin d) (Fin d) ℝ)‖) ^ 2 ≤
      ENNReal.ofReal (32 * M ^ 4) * ENNReal.ofReal (max
        ‖childAvgA (c ω) (hc ω) ℓ k - a ℓ • (1 : Matrix (Fin d) (Fin d) ℝ)‖
        ‖childAvgB (c ω) (hc ω) ℓ k - b ℓ • (1 : Matrix (Fin d) (Fin d) ℝ)‖) ^ 2 +
        ENNReal.ofReal (18 * M ^ 4 * δ ^ 2) := by
    intro ω
    have h := max_opNorm_coarse_sub_le hM (c ω) (hc ω) hℓk ⟨(hbd ℓ).1, (hbd ℓ).2.1⟩
      ⟨(hbd ℓ).2.2.1, (hbd ℓ).2.2.2.1⟩ (hbd ℓ).2.2.2.2 (hbd k).1 (hbd k).2.2.1
      (hbd k).2.2.2.2 (hant hℓk) (hbnt hℓk)
    set G := max ‖childAvgA (c ω) (hc ω) ℓ k - a ℓ • (1 : Matrix (Fin d) (Fin d) ℝ)‖
        ‖childAvgB (c ω) (hc ω) ℓ k - b ℓ • (1 : Matrix (Fin d) (Fin d) ℝ)‖ with hG
    have hG0 : 0 ≤ G := le_max_of_le_left (norm_nonneg _)
    have hX0 : 0 ≤ max ‖triadicA c hc k ω - a k • (1 : Matrix (Fin d) (Fin d) ℝ)‖
        ‖triadicB c hc k ω - b k • (1 : Matrix (Fin d) (Fin d) ℝ)‖ :=
      le_max_of_le_left (norm_nonneg _)
    have hsq := pow_le_pow_left₀ hX0 h 2
    have hM40 : 0 ≤ M ^ 4 := by positivity
    have hsq2 : (4 * M ^ 2 * G + 3 * M ^ 2 * δ) ^ 2 ≤ 32 * M ^ 4 * G ^ 2 + 18 * M ^ 4 * δ ^ 2 := by
      nlinarith [sq_nonneg (4 * M ^ 2 * G - 3 * M ^ 2 * δ)]
    rw [← ENNReal.ofReal_pow hX0]
    calc _ ≤ ENNReal.ofReal (32 * M ^ 4 * G ^ 2 + 18 * M ^ 4 * δ ^ 2) :=
          ENNReal.ofReal_le_ofReal (hsq.trans hsq2)
      _ = _ := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hG0]
  have hC0 : 0 ≤ 2 * (2 * ((d : ℝ) * M) ^ 2 + 2 * M ^ 2) := by positivity
  calc coarseDeviation μ c hc a b k
      ≤ ∫⁻ ω, (ENNReal.ofReal (32 * M ^ 4) * ENNReal.ofReal (max
        ‖childAvgA (c ω) (hc ω) ℓ k - a ℓ • (1 : Matrix (Fin d) (Fin d) ℝ)‖
        ‖childAvgB (c ω) (hc ω) ℓ k - b ℓ • (1 : Matrix (Fin d) (Fin d) ℝ)‖) ^ 2 +
        ENNReal.ofReal (18 * M ^ 4 * δ ^ 2)) ∂μ := lintegral_mono hpt
    _ = ENNReal.ofReal (32 * M ^ 4) * ∫⁻ ω, ENNReal.ofReal (max
        ‖childAvgA (c ω) (hc ω) ℓ k - a ℓ • (1 : Matrix (Fin d) (Fin d) ℝ)‖
        ‖childAvgB (c ω) (hc ω) ℓ k - b ℓ • (1 : Matrix (Fin d) (Fin d) ℝ)‖) ^ 2 ∂μ +
        ENNReal.ofReal (18 * M ^ 4 * δ ^ 2) := by
      rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const, measure_univ, mul_one]
    _ ≤ ENNReal.ofReal (32 * M ^ 4) * (ENNReal.ofReal (2 * d * 3 ^ d * N) *
        ENNReal.ofReal (2 * (2 * ((d : ℝ) * M) ^ 2 + 2 * M ^ 2))) +
        ENNReal.ofReal (18 * M ^ 4 * δ ^ 2) := by
      gcongr
      exact hD2.trans (mul_le_mul_right hv _)
    _ = ENNReal.ofReal (32 * M ^ 4 * (2 * d * 3 ^ d * N * (2 * (2 * ((d : ℝ) * M) ^ 2 +
        2 * M ^ 2))) + 18 * M ^ 4 * δ ^ 2) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ _ := by
      rw [hrpow]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : 0 ≤ 64 * M ^ 4 * d * 3 ^ d * (2 * (2 * ((d : ℝ) * M) ^ 2 + 2 * M ^ 2)) * δ ^ 2 :=
        by positivity
      have h2 : 0 ≤ 18 * M ^ 4 * N := by positivity
      nlinarith [h1, h2]

end LatticeHC

end
