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
import LatticeHC.Support.AppendixA.ScalarMeans
import LatticeHC.Support.AppendixA.UniverseReduction

/-!
# A bound on the deviation of the coarse-grained matrices

The deviation `v_k = E max(‖A_{□_k} − a_k‖, ‖B_{□_k} − b_k‖)²` is at most `2(2(dM)² + 2M²)` under a
moment bound of order two and `|a_k|, |b_k| ≤ M`, from the `L²` bounds of the coarse-grained
matrices (`lintegral_norm_coarse_pow_le`).
-/

universe u

open MeasureTheory ProbabilityTheory Filter Topology LatticeProb Matrix
open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- The operator norm of a random matrix with measurable entries is measurable: the norm is
continuous in the entries. -/
theorem measurable_norm_of_measurable_entries {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → Matrix (Fin d) (Fin d) ℝ} (hX : ∀ i j, Measurable fun ω => X ω i j) :
    Measurable fun ω => ‖X ω‖ := by
  have h1 : Measurable fun ω => (fun i j => X ω i j : Fin d → Fin d → ℝ) :=
    measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => hX i j
  have h2 : Continuous fun f : Fin d → Fin d → ℝ =>
      ‖(Matrix.of f : Matrix (Fin d) (Fin d) ℝ)‖ :=
    continuous_norm.comp continuous_id
  exact h2.measurable.comp h1

/-- The squared distance of a matrix `X` to a scalar matrix `x • 1` with `|x| ≤ M` is at most
`2 ‖X‖² + 2 M²`. -/
theorem sq_norm_sub_smul_one_le (X : Matrix (Fin d) (Fin d) ℝ) {x M : ℝ} (hx : |x| ≤ M) :
    ‖X - x • (1 : Matrix (Fin d) (Fin d) ℝ)‖ ^ 2 ≤ 2 * ‖X‖ ^ 2 + 2 * M ^ 2 := by
  have h1 : ‖x • (1 : Matrix (Fin d) (Fin d) ℝ)‖ ≤ M := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |x| * ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖ ≤ |x| * 1 :=
          mul_le_mul_of_nonneg_left norm_one_matrix_le (abs_nonneg x)
      _ ≤ M := by rw [mul_one]; exact hx
  have h2 : ‖X - x • (1 : Matrix (Fin d) (Fin d) ℝ)‖ ≤ ‖X‖ + M :=
    (norm_sub_le _ _).trans (add_le_add le_rfl h1)
  have h3 : 0 ≤ ‖X - x • (1 : Matrix (Fin d) (Fin d) ℝ)‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖X‖ - M), mul_self_le_mul_self h3 h2]

/-- **The deviation `v_k` is finite and bounded by a constant of `(d, M)`.**
`coarseDeviation` is `E max(‖A_k - a_k‖, ‖B_k - b_k‖)²`; with `|a_k|, |b_k| ≤ M` it is at most
`2 (E‖A_k‖² + E‖B_k‖² + 2M²)`, by `lintegral_norm_coarse_pow_le` with `q = 2` and `a_k ≤ M`. -/
theorem coarseDeviation_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M : ℝ} {c : Ω → Edge d → ℝ} (hc : ∀ ω e, 0 < c ω e)
    (hcm : ∀ e, Measurable fun ω => c ω e) (hmom : MomentBound μ c M 2) {a b : ℕ → ℝ}
    (ha : ∀ n, |a n| ≤ M) (hb : ∀ n, |b n| ≤ M) (k : ℕ) :
    coarseDeviation μ c hc a b k ≤ ENNReal.ofReal (2 * (2 * (d * M) ^ 2 + 2 * M ^ 2)) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (ha 0)
  have hcm' : Measurable c := measurable_pi_lambda _ hcm
  have hAm : Measurable fun ω => ‖triadicA c hc k ω‖ :=
    measurable_norm_of_measurable_entries fun i j => measurable_triadicA hcm' hc k i j
  have hBm : Measurable fun ω => ‖triadicB c hc k ω‖ :=
    measurable_norm_of_measurable_entries fun i j => measurable_triadicB hcm' hc k i j
  have hf : Measurable fun ω => ENNReal.ofReal ‖triadicA c hc k ω‖ ^ 2 :=
    (ENNReal.measurable_ofReal.comp hAm).pow_const 2
  have hg : Measurable fun ω => ENNReal.ofReal ‖triadicB c hc k ω‖ ^ 2 :=
    (ENNReal.measurable_ofReal.comp hBm).pow_const 2
  obtain ⟨hA, hB⟩ := lintegral_norm_coarse_pow_le hc hcm hmom (by norm_num : (1 : ℝ) ≤ 2)
    (0 : Site d) (L := 3 ^ k) (Nat.one_le_pow _ _ (by norm_num))
  simp only [ENNReal.rpow_two] at hA hB
  have hpt : ∀ ω, ENNReal.ofReal (max ‖triadicA c hc k ω - a k • (1 : Matrix (Fin d) (Fin d) ℝ)‖
      ‖triadicB c hc k ω - b k • (1 : Matrix (Fin d) (Fin d) ℝ)‖) ^ 2 ≤
      2 * ENNReal.ofReal ‖triadicA c hc k ω‖ ^ 2 + 2 * ENNReal.ofReal ‖triadicB c hc k ω‖ ^ 2 +
        ENNReal.ofReal (4 * M ^ 2) := by
    intro ω
    have hx := sq_norm_sub_smul_one_le (triadicA c hc k ω) (ha k)
    have hy := sq_norm_sub_smul_one_le (triadicB c hc k ω) (hb k)
    have hmax : 0 ≤ max ‖triadicA c hc k ω - a k • (1 : Matrix (Fin d) (Fin d) ℝ)‖
        ‖triadicB c hc k ω - b k • (1 : Matrix (Fin d) (Fin d) ℝ)‖ :=
      le_max_of_le_left (norm_nonneg _)
    have hsq : max ‖triadicA c hc k ω - a k • (1 : Matrix (Fin d) (Fin d) ℝ)‖
        ‖triadicB c hc k ω - b k • (1 : Matrix (Fin d) (Fin d) ℝ)‖ ^ 2 ≤
        2 * ‖triadicA c hc k ω‖ ^ 2 + 2 * ‖triadicB c hc k ω‖ ^ 2 + 4 * M ^ 2 := by
      have hx0 := sq_nonneg ‖triadicA c hc k ω - a k • (1 : Matrix (Fin d) (Fin d) ℝ)‖
      have hy0 := sq_nonneg ‖triadicB c hc k ω - b k • (1 : Matrix (Fin d) (Fin d) ℝ)‖
      rcases max_choice ‖triadicA c hc k ω - a k • (1 : Matrix (Fin d) (Fin d) ℝ)‖
          ‖triadicB c hc k ω - b k • (1 : Matrix (Fin d) (Fin d) ℝ)‖ with h | h <;>
        rw [h] <;> nlinarith
    rw [← ENNReal.ofReal_pow hmax]
    calc _ ≤ ENNReal.ofReal (2 * ‖triadicA c hc k ω‖ ^ 2 + 2 * ‖triadicB c hc k ω‖ ^ 2 +
          4 * M ^ 2) := ENNReal.ofReal_le_ofReal hsq
      _ = _ := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
          ENNReal.ofReal_ofNat]
  calc coarseDeviation μ c hc a b k
      ≤ ∫⁻ ω, (2 * ENNReal.ofReal ‖triadicA c hc k ω‖ ^ 2 +
          2 * ENNReal.ofReal ‖triadicB c hc k ω‖ ^ 2 + ENNReal.ofReal (4 * M ^ 2)) ∂μ :=
        lintegral_mono hpt
    _ = 2 * ∫⁻ ω, ENNReal.ofReal ‖triadicA c hc k ω‖ ^ 2 ∂μ +
          2 * ∫⁻ ω, ENNReal.ofReal ‖triadicB c hc k ω‖ ^ 2 ∂μ + ENNReal.ofReal (4 * M ^ 2) := by
        rw [lintegral_add_right _ measurable_const, lintegral_add_left (hf.const_mul 2),
          lintegral_const_mul _ hf, lintegral_const_mul _ hg, lintegral_const, measure_univ,
          mul_one]
    _ ≤ 2 * ENNReal.ofReal (d * M) ^ 2 + 2 * ENNReal.ofReal (d * M) ^ 2 +
          ENNReal.ofReal (4 * M ^ 2) := by
        gcongr
        · exact hA
        · exact hB
    _ = ENNReal.ofReal (2 * (2 * (d * M) ^ 2 + 2 * M ^ 2)) := by
        have hdM : 0 ≤ (d : ℝ) * M := mul_nonneg (Nat.cast_nonneg d) hM
        rw [← ENNReal.ofReal_pow hdM, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

end LatticeHC

end
