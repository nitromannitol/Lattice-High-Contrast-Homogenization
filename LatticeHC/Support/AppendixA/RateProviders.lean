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
import LatticeHC.Support.AppendixA.CoefficientUpperB
import LatticeHC.Support.AppendixA.CoefficientUpper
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
import LatticeHC.Support.AppendixA.CoarseMomentsLq
import LatticeHC.Support.AppendixA.CoarseEntryIntegrable
import LatticeHC.Support.AppendixA.DirichletHarmonic
import LatticeHC.Support.AppendixA.PartitionAverageA
import LatticeHC.Support.AppendixA.PartitionAverageB
import LatticeHC.Support.AppendixA.CorrectorMean
import LatticeHC.Support.AppendixA.CorrectorCurl
import LatticeHC.Support.AppendixA.CorrectorDiv
import LatticeHC.Support.AppendixA.UniverseReduction
import LatticeHC.Support.AppendixA.CoarseLaw
import LatticeHC.Support.AppendixA.CorrectorPackage
import LatticeHC.Support.AppendixA.EffectivePositive
import LatticeHC.Support.AppendixA.EffectiveUpper
import LatticeHC.Support.AppendixA.AntitoneMeans
import LatticeHC.Support.AppendixA.MeanTiles
import LatticeHC.Support.AppendixA.ScalarMeans
import LatticeHC.Support.AppendixA.DeviationBound
import LatticeHC.Support.AppendixA.FluctuationGap
import LatticeHC.Support.AppendixA.CoarseComparison
import LatticeHC.Support.AppendixA.GapApproximation
import LatticeHC.Support.AppendixA.BlockAverageVariance
import LatticeHC.Support.AppendixA.EffectiveConductivityProvider
import LatticeHC.Support.AppendixA.VarianceFluct
import LatticeHC.Support.AppendixA.FiniteRangeFrozenForm
import LatticeHC.Support.AppendixA.CoarseFrozenForm
import LatticeHC.Support.AppendixA.VarianceGap
import LatticeHC.Support.AppendixA.FiniteRangeDecay

/-!
# The providers of `p:finite-range` and `p:coarse`

The assembly of Appendix A from its sub-lemmas: part (i) of `p:finite-range` (scalar,
decreasing means), part (ii) from the lattice weak-norm input (Steps 2–5, through the universe
reduction), and `p:coarse` from `p:finite-range` applied to the finite-range approximations,
with the transfer to every side and the fluctuation bound. The weak-norm input enters as an
explicit hypothesis of each provider; the frozen statements supply `weak_norm_input`.
-/

universe u

open MeasureTheory ProbabilityTheory Filter Topology LatticeProb Matrix
open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace LatticeHC.AppA

open LatticeHC

variable {d : ℕ}

/-! ## §1 Variance of the coarse-grained matrices under a finite range (Step 2) -/

/-- **The two variance bounds of `p:finite-range`**: `variance_bound_var` and
`variance_bound_fluct` with the larger constant. -/
theorem variance_bounds (hd : 1 ≤ d) (M : ℝ) (hM : 1 ≤ M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {R : ℝ}, 0 ≤ R → ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] (c : Ω → Edge d → ℝ) (hc : ∀ ω e, 0 < c ω e),
      (∀ e, Measurable fun ω => c ω e) → IsFiniteRangeLaw d M R μ c → ∀ a b : ℕ → ℝ,
      (∀ n i j, ∫ ω, triadicA c hc n ω i j ∂μ = a n * (1 : Matrix (Fin d) (Fin d) ℝ) i j ∧
        ∫ ω, triadicB c hc n ω i j ∂μ = b n * (1 : Matrix (Fin d) (Fin d) ℝ) i j) →
      (∀ n, M⁻¹ ≤ a n ∧ a n ≤ M ∧ M⁻¹ ≤ b n ∧ b n ≤ M ∧ (b n)⁻¹ ≤ a n) →
      Antitone a → Antitone b → ∀ ℓ k : ℕ, ℓ ≤ k → R < (3 : ℝ) ^ ℓ →
        coarseDeviation μ c hc a b k ≤ ENNReal.ofReal (K * ((3 : ℝ) ^ (-((d : ℝ) * ((k : ℝ) - ℓ))) +
          (a ℓ - (b ℓ)⁻¹ - (a k - (b k)⁻¹)) ^ ((2 : ℝ) / 3))) ∧
        coarseDeviation μ c hc a b k ≤ ENNReal.ofReal (K * ((a ℓ - (b ℓ)⁻¹) ^ 2 +
          (3 : ℝ) ^ (-((d : ℝ) * ((k : ℝ) - ℓ))))) := by
  obtain ⟨K₁, hK₁, h₁⟩ := variance_bound_var hd M hM
  obtain ⟨K₂, hK₂, h₂⟩ := variance_bound_fluct hd M hM
  refine ⟨max K₁ K₂, le_max_of_le_left hK₁, fun {R} hR Ω _ μ _ c hc hcm hfr a b hab hbd ha hb ℓ k
    hℓk hRℓ => ⟨?_, ?_⟩⟩
  · refine (h₁ hR μ c hc hcm hfr a b hab hbd ha hb ℓ k hℓk hRℓ).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) ?_))
    have hbk : 0 < b k := lt_of_lt_of_le (inv_pos.2 (by linarith)) (hbd k).2.2.1
    have hinv : (b ℓ)⁻¹ ≤ (b k)⁻¹ := inv_anti₀ hbk (hb hℓk)
    have hx : 0 ≤ a ℓ - (b ℓ)⁻¹ - (a k - (b k)⁻¹) := by linarith [ha hℓk]
    exact add_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hx _)
  · refine (h₂ hR μ c hc hcm hfr a b hab hbd ha hb ℓ k hℓk hRℓ).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) ?_))
    exact add_nonneg (sq_nonneg _) (Real.rpow_nonneg (by norm_num) _)

/-! ## §2 Assembly of `finite_range_rate` -/

/-- **Part (i) of `p:finite-range`**: scalar means `a_n, b_n ∈ [M⁻¹, M]`,
`0 ≤ a_n - b_n⁻¹ ≤ M`, decreasing. Glue over `momentBound_of_isFiniteRangeLaw`
(order `1 ≤ P`), `exists_coarse_means` for the cubes `□_n` (`z = 0`, `L = 3^n`) and
`antitone_triadic_means`. -/
theorem finite_range_part_one (hd : 1 ≤ d) {M R : ℝ} (hM : 0 < M) {Ω : Type u}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (c : Ω → Edge d → ℝ)
    (hc : ∀ ω e, 0 < c ω e) (hcm : ∀ e, Measurable fun ω => c ω e)
    (h : IsFiniteRangeLaw d M R μ c) :
    ∃ a b : ℕ → ℝ, (∀ n, M⁻¹ ≤ a n ∧ a n ≤ M ∧ M⁻¹ ≤ b n ∧ b n ≤ M ∧
        (∀ i j, ∫ ω, triadicA c hc n ω i j ∂μ = a n * (1 : Matrix (Fin d) (Fin d) ℝ) i j) ∧
        (∀ i j, ∫ ω, triadicB c hc n ω i j ∂μ = b n * (1 : Matrix (Fin d) (Fin d) ℝ) i j) ∧
        0 ≤ a n - (b n)⁻¹ ∧ a n - (b n)⁻¹ ≤ M) ∧ Antitone a ∧ Antitone b := by
  have hP : (1 : ℝ) ≤ momentExp d := one_le_momentExp d
  have hmom : MomentBound μ c M 1 := momentBound_of_isFiniteRangeLaw hcm h zero_le_one hP
  obtain ⟨a, b, hab, hbd⟩ := exists_coarse_means hd hM hc hcm h.1 h.2.1 hmom
  obtain ⟨hant, hantb⟩ := antitone_triadic_means hd hc hcm hmom hab
  refine ⟨fun n => a (3 ^ n), fun n => b (3 ^ n), fun n => ?_, hant, hantb⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hbd (3 ^ n) (Nat.one_le_pow _ _ (by norm_num))
  have hb0 : 0 < b (3 ^ n) := lt_of_lt_of_le (inv_pos.2 hM) h3
  have hinv : (b (3 ^ n))⁻¹ ≤ a (3 ^ n) := by
    rw [inv_eq_one_div, div_le_iff₀ hb0]
    exact h5
  refine ⟨h1, h2, h3, h4, fun i j => (hab 0 (3 ^ n) (Nat.one_le_pow _ _ (by norm_num)) i j).1,
    fun i j => (hab 0 (3 ^ n) (Nat.one_le_pow _ _ (by norm_num)) i j).2, by linarith, ?_⟩
  have : 0 ≤ (b (3 ^ n))⁻¹ := inv_nonneg.2 hb0.le
  linarith

/-- **`finite_range_rate`**, the provider, with the frozen type and `WeakNormInput` replaced by its
instance at `d`, unfolded. (Part (i) is `finite_range_part_one`, part (ii) is
`finite_range_decay_type0` transported to `Ω : Type u` by `finite_range_decay_reduce`.) -/
theorem finite_range_rate_provider {d : ℕ} (hd : 2 ≤ d)
    (hWeak : ∃ κ₀ ε₀ C₀ C₁ C₂ : ℝ, 0 < κ₀ ∧ κ₀ ≤ 1 ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧
    ∀ M : ℝ, 2 ≤ M → ∃ C : ℝ, ∀ R : ℝ, 0 ≤ R →
    ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (c : Ω → Edge d → ℝ) (hc : ∀ ω e, 0 < c ω e), (∀ e, Measurable fun ω => c ω e) →
      IsFiniteRangeLaw d M R μ c → ∀ a b : ℕ → ℝ,
      (∀ n i j, ∫ ω, triadicA c hc n ω i j ∂μ = a n * (1 : Matrix (Fin d) (Fin d) ℝ) i j ∧
        ∫ ω, triadicB c hc n ω i j ∂μ = b n * (1 : Matrix (Fin d) (Fin d) ℝ) i j) →
      (∀ n : ℕ, ⌈Real.logb 3 (C₀ * (R + 1))⌉₊ + 4 ≤ n →
        ENNReal.ofReal ((a n - (b n)⁻¹) ^ 2) ≤ ENNReal.ofReal C *
          (∑ k ∈ Finset.Icc ⌈Real.logb 3 (C₀ * (R + 1))⌉₊ n,
              ENNReal.ofReal ((3 : ℝ) ^ (-(κ₀ * ((n : ℝ) - k)))) *
                (coarseDeviation μ c hc a b k +
                  ENNReal.ofReal (a k - (b k)⁻¹ - (a n - (b n)⁻¹))) +
            ENNReal.ofReal ((3 : ℝ) ^ (-(κ₀ * ((n : ℝ) - ⌈Real.logb 3 (C₀ * (R + 1))⌉₊)))))) ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ n₀ : ℕ, ⌈Real.logb 3 (C₀ * (R + 1))⌉₊ ≤ n₀ →
        a n₀ - (b n₀)⁻¹ ≤ ε / M →
        ∀ (c' : Ω → Edge d → ℝ) (hc' : ∀ ω e, 0 < c' ω e),
          (∀ ω e, c' ω e = c ω e / Real.sqrt (a n₀ / b n₀)) → ∀ a' b' : ℕ → ℝ,
          (∀ n i j,
            ∫ ω, triadicA c' hc' n ω i j ∂μ = a' n * (1 : Matrix (Fin d) (Fin d) ℝ) i j ∧
            ∫ ω, triadicB c' hc' n ω i j ∂μ = b' n * (1 : Matrix (Fin d) (Fin d) ℝ) i j) →
          ∀ n : ℕ, n₀ + ⌈C₁ * Real.log (2 + M)⌉₊ + 4 ≤ n →
            ENNReal.ofReal (a' n - (b' n)⁻¹) ≤ ENNReal.ofReal C₂ *
              (∑ k ∈ Finset.Icc (n₀ + ⌈C₁ * Real.log (2 + M)⌉₊) n,
                  ENNReal.ofReal ((3 : ℝ) ^ (-(κ₀ * ((n : ℝ) - k)))) *
                    (coarseDeviation μ c' hc' a' b' k +
                      ENNReal.ofReal (a' k - (b' k)⁻¹ - (a' n - (b' n)⁻¹))) +
                ENNReal.ofReal ((3 : ℝ) ^ (-(κ₀ *
                  ((n : ℝ) - (n₀ + ⌈C₁ * Real.log (2 + M)⌉₊ : ℕ))))))) :
    ∃ κ C₀ : ℝ, 0 < κ ∧ κ < 1 ∧ ∀ M : ℝ, 2 ≤ M → ∃ C : ℝ, ∀ R : ℝ, 0 ≤ R →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (c : Ω → Edge d → ℝ) (hc : ∀ ω e, 0 < c ω e), (∀ e, Measurable fun ω => c ω e) →
        IsFiniteRangeLaw d M R μ c →
      ∃ a b : ℕ → ℝ, (∀ n, M⁻¹ ≤ a n ∧ a n ≤ M ∧ M⁻¹ ≤ b n ∧ b n ≤ M ∧
          (∀ i j, ∫ ω, triadicA c hc n ω i j ∂μ = a n * (1 : Matrix (Fin d) (Fin d) ℝ) i j) ∧
          (∀ i j, ∫ ω, triadicB c hc n ω i j ∂μ = b n * (1 : Matrix (Fin d) (Fin d) ℝ) i j) ∧
          0 ≤ a n - (b n)⁻¹ ∧ a n - (b n)⁻¹ ≤ M) ∧ Antitone a ∧ Antitone b ∧
        ∀ n : ℕ, ⌈Real.logb 3 (C₀ * (R + 1))⌉ ≤ (n : ℤ) →
          a n - (b n)⁻¹ ≤ C * (3 : ℝ) ^ (-(κ * ((n : ℝ) - ⌈Real.logb 3 (C₀ * (R + 1))⌉))) := by
  obtain ⟨κ, C₀, hκ, hκ1, hdec⟩ := finite_range_decay_reduce (finite_range_decay_type0 hd hWeak)
  refine ⟨κ, C₀, hκ, hκ1, fun M hM => ?_⟩
  obtain ⟨C, hC⟩ := hdec M hM
  refine ⟨C, fun R hR Ω _ μ _ c hc hcm hfr => ?_⟩
  obtain ⟨a, b, hab, ha, hb⟩ := finite_range_part_one (by omega) (by linarith) μ c hc hcm hfr
  refine ⟨a, b, hab, ha, hb, ?_⟩
  refine hC R hR μ c hc hcm hfr a b (fun n i j => ⟨(hab n).2.2.2.2.1 i j, (hab n).2.2.2.2.2.1 i j⟩)
    (fun n => ⟨(hab n).1, (hab n).2.1, (hab n).2.2.1, (hab n).2.2.2.1, ?_⟩) ha hb
  have hb0 : 0 < b n := lt_of_lt_of_le (inv_pos.2 (by linarith)) (hab n).2.2.1
  have := (hab n).2.2.2.2.2.2.1
  have h2 : (b n)⁻¹ ≤ a n := by linarith
  exact h2

/-! ## §3 The transfer `p:coarse` -/

/-- **The triadic gap rate for the approximated conductances** (proof of `p:coarse`):
there is `κ₁(d, γ) > 0` such that for every `M ≥ 2` there is `C(d, γ, M)` and, under (H1), (H2),
stationary `c`, scalar means `a(L), b(L)` of every cube with `a(3^n) - b(3^n)⁻¹ ≤ C 3^{-κ₁ n}`.
The means come from `exists_coarse_means` (the law of `c` is shift stationary by
`isEdgeShiftStationary_of_isStationary`, point symmetric by (H1), `M`-bounded by
`momentBound_of_hypH1_c`) and
`antitone_triadic_means`; with `κ, C₀` of `gap_bound_of_approximation`, `α = d/P_γ ≤ γ/2`
(`div_ratioExp_le`) and `κ₁ = κ(γ - α)/(κ + γ)`, `gap_bound_of_approximation` at `R = 3^{⌈tn⌉}`
gives the rate for `n ≥ N`; for `n < N` use `a - b⁻¹ ≤ a ≤ M`. -/
theorem triadic_gap_rate (hd : 3 ≤ d) (γ : ℝ) (hγ : 0 < γ) (hFR : FiniteRangeRateConcl.{u} d) :
    ∃ κ₁ : ℝ, 0 < κ₁ ∧ ∀ M : ℝ, 2 ≤ M → ∃ C : ℝ,
      ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (τ : LatticeAction d μ) (c : Ω → Edge d → ℝ) (hc : ∀ ω e, 0 < c ω e)
        (m : Ω → Site d → ℝ) (cR : ℕ → Ω → Edge d → ℝ),
        (∀ e, Measurable fun ω => c ω e) → (∀ R e, Measurable fun ω => cR R ω e) →
        IsStationary τ c → HypH1 d M μ c m cR → HypH2 d γ M μ c cR →
      ∃ a b : ℕ → ℝ, CubeMeans μ c hc a b ∧
        (∀ L : ℕ, 1 ≤ L → M⁻¹ ≤ a L ∧ a L ≤ M ∧ M⁻¹ ≤ b L ∧ b L ≤ M ∧ 1 ≤ a L * b L) ∧
        Antitone (fun n : ℕ => a (3 ^ n)) ∧ Antitone (fun n : ℕ => b (3 ^ n)) ∧
        ∀ n : ℕ, a (3 ^ n) - (b (3 ^ n))⁻¹ ≤ C * (3 : ℝ) ^ (-(κ₁ * n)) := by
  obtain ⟨κ, C₀, hκ, -, hG⟩ := gap_bound_of_approximation hd γ hFR
  have hα0 : 0 ≤ (d : ℝ) / ratioExp d γ := by
    unfold ratioExp
    positivity
  have hαγ : (d : ℝ) / ratioExp d γ < γ := (div_ratioExp_le hγ (by omega)).trans_lt (by linarith)
  have hκ₁ : 0 < κ * (γ - (d : ℝ) / ratioExp d γ) / (κ + γ) := by
    have : 0 < γ - (d : ℝ) / ratioExp d γ := by linarith
    positivity
  refine ⟨κ * (γ - (d : ℝ) / ratioExp d γ) / (κ + γ), hκ₁, fun M hM => ?_⟩
  obtain ⟨Cg, hCg0, hCg⟩ := hG M hM
  obtain ⟨N, K, hK0, hK⟩ := triadic_exponent_arithmetic hκ hγ hα0 hαγ C₀ M
  have hpow : ∀ n : ℕ, 0 ≤ (3 : ℝ) ^ (-(κ * (γ - (d : ℝ) / ratioExp d γ) / (κ + γ) * n)) :=
    fun n => by positivity
  refine ⟨max (Cg * K) (M * (3 : ℝ) ^ (κ * (γ - (d : ℝ) / ratioExp d γ) / (κ + γ) * (N + 1 : ℕ))),
    ?_⟩
  intro Ω _ μ _ τ c hc m cR hcm hcRm hst hH1 hH2
  have hP : (1 : ℝ) ≤ momentExp d := one_le_momentExp d
  have hmom : MomentBound μ c M 1 := momentBound_of_hypH1_c hcm hH1 zero_le_one hP
  obtain ⟨a, b, hab, hbd⟩ := exists_coarse_means (by omega) (by linarith) hc hcm
    (isEdgeShiftStationary_of_isStationary τ hcm hst) hH1.2.1 hmom
  obtain ⟨hant, hbnt⟩ := antitone_triadic_means (by omega) hc hcm hmom hab
  refine ⟨a, b, hab, hbd, hant, hbnt, fun n => ?_⟩
  by_cases hn : N + 1 ≤ n
  · obtain ⟨hr, hb⟩ := hK n (by omega) (3 ^ ⌈(κ + (d : ℝ) / ratioExp d γ) / (κ + γ) * n⌉₊) rfl
    have hj : 1 ≤ ⌈(κ + (d : ℝ) / ratioExp d γ) / (κ + γ) * n⌉₊ := by
      refine Nat.one_le_iff_ne_zero.2 (Nat.pos_iff_ne_zero.1 (Nat.ceil_pos.2 ?_))
      have hn1 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      positivity
    have hR2 : 2 ≤ 3 ^ ⌈(κ + (d : ℝ) / ratioExp d γ) / (κ + γ) * n⌉₊ :=
      calc 2 ≤ 3 ^ 1 := by norm_num
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hj
    have h1 := hCg μ c hc m cR hcm hcRm hH1 hH2 a b hab hbd n _ hR2 hr
    calc _ ≤ Cg * K * (3 : ℝ) ^ (-(κ * (γ - (d : ℝ) / ratioExp d γ) / (κ + γ) * n)) := by
          rw [mul_assoc]
          exact h1.trans (mul_le_mul_of_nonneg_left hb hCg0)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (hpow n)
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hbd (3 ^ n) (Nat.one_le_pow _ _ (by norm_num))
    have hb0 : 0 < b (3 ^ n) := lt_of_lt_of_le (inv_pos.2 (by linarith)) h3
    have hlt : a (3 ^ n) - (b (3 ^ n))⁻¹ ≤ M := by
      have : 0 ≤ (b (3 ^ n))⁻¹ := inv_nonneg.2 hb0.le
      linarith
    have hκ₁0 := hκ₁.le
    have hge : 1 ≤ (3 : ℝ) ^ (κ * (γ - (d : ℝ) / ratioExp d γ) / (κ + γ) * (N + 1 : ℕ)) *
        (3 : ℝ) ^ (-(κ * (γ - (d : ℝ) / ratioExp d γ) / (κ + γ) * n)) := by
      rw [← Real.rpow_add (by norm_num)]
      refine Real.one_le_rpow (by norm_num) ?_
      have : (n : ℝ) ≤ (N + 1 : ℕ) := by exact_mod_cast (by omega : n ≤ N + 1)
      nlinarith
    calc _ ≤ M := hlt
      _ ≤ M * ((3 : ℝ) ^ (κ * (γ - (d : ℝ) / ratioExp d γ) / (κ + γ) * (N + 1 : ℕ)) *
            (3 : ℝ) ^ (-(κ * (γ - (d : ℝ) / ratioExp d γ) / (κ + γ) * n))) :=
          le_mul_of_one_le_right (by linarith) hge
      _ = M * (3 : ℝ) ^ (κ * (γ - (d : ℝ) / ratioExp d γ) / (κ + γ) * (N + 1 : ℕ)) *
            (3 : ℝ) ^ (-(κ * (γ - (d : ℝ) / ratioExp d γ) / (κ + γ) * n)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (hpow n)

/-- **From the triadic scales to every side `L`** (proof of `p:coarse`; two-scale version of
the tiling). If `a(3^n) ≤ D + C₁ 3^{-κ n}` and `b(3^n) ≤ D⁻¹ + C₁ 3^{-κ n}` then, for every `L ≥ 1`,
`|a(L) - D| + |b(L)⁻¹ - D| ≤ C L^{-κ/(1+κ)}`, with `C = C(d, M, κ, C₁)` independent of the
probability space. Route: `mean_le_of_tiles` supplies the hypothesis of `side_rate_arith`. -/
theorem general_side_rate (hd : 1 ≤ d) {M κ C₁ : ℝ} (hM : 1 ≤ M) (hκ : 0 < κ) (hC₁ : 0 ≤ C₁) :
    ∃ C : ℝ, ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {c : Ω → Edge d → ℝ} (hc : ∀ ω e, 0 < c ω e),
      (∀ e, Measurable fun ω => c ω e) → MomentBound μ c M 1 → ∀ {a b : ℕ → ℝ},
      CubeMeans μ c hc a b →
      (∀ L : ℕ, 1 ≤ L → M⁻¹ ≤ a L ∧ a L ≤ M ∧ M⁻¹ ≤ b L ∧ b L ≤ M ∧ 1 ≤ a L * b L) →
      ∀ {D : ℝ}, M⁻¹ ≤ D → D ≤ M →
      (∀ n : ℕ, a (3 ^ n) ≤ D + C₁ * (3 : ℝ) ^ (-(κ * n))) →
      (∀ n : ℕ, b (3 ^ n) ≤ D⁻¹ + C₁ * (3 : ℝ) ^ (-(κ * n))) →
      ∀ L : ℕ, 1 ≤ L → |a L - D| ≤ C * (L : ℝ) ^ (-(κ / (1 + κ))) ∧
        |(b L)⁻¹ - D| ≤ C * (L : ℝ) ^ (-(κ / (1 + κ))) := by
  obtain ⟨C, hC⟩ := side_rate_arith hM hκ hC₁
  refine ⟨C, fun {Ω _ μ _ c} hc hcm hmom {a b} hab hbd {D} hD1 hD2 hA hB L hL => ?_⟩
  exact hC hbd (fun m L hm hmL => mean_le_of_tiles hd hM hc hcm hmom hab hbd hm hmL) hD1 hD2 hA hB
    L hL

/-- **`coarse_grained_rate`**, the provider, with the frozen type and `WeakNormInput` replaced by
its instance at `d`, unfolded. Assembly: `hFR` is `finite_range_rate_provider` (in the universe
`u`); `triadic_gap_rate` gives the triadic rate with exponent `κ₁`; `general_side_rate` extends to
every side with exponent `κ₂ = κ₁/(1+κ₁)`; `coarse_dev_le_sqrt_gap` with the triangle inequality
gives `∫⁻‖A - D‖ + ∫⁻‖B - D⁻¹‖ ≤ C L^{-κ₂/2}`, so `κ = κ₂/2` (paper: `κ_* = κ₁/2`, here a worse
`κ₁` because of the two-scale tiling). The clause `∀ z` holds because `general_side_rate` and
`coarse_dev_le_sqrt_gap` are stated for every cube (`CubeMeans` is uniform in `z`). -/
theorem coarse_grained_rate_provider {d : ℕ} (hd : 3 ≤ d) (γ : ℝ) (hγ : 0 < γ)
    (hWeak : ∃ κ₀ ε₀ C₀ C₁ C₂ : ℝ, 0 < κ₀ ∧ κ₀ ≤ 1 ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧
    ∀ M : ℝ, 2 ≤ M → ∃ C : ℝ, ∀ R : ℝ, 0 ≤ R →
    ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (c : Ω → Edge d → ℝ) (hc : ∀ ω e, 0 < c ω e), (∀ e, Measurable fun ω => c ω e) →
      IsFiniteRangeLaw d M R μ c → ∀ a b : ℕ → ℝ,
      (∀ n i j, ∫ ω, triadicA c hc n ω i j ∂μ = a n * (1 : Matrix (Fin d) (Fin d) ℝ) i j ∧
        ∫ ω, triadicB c hc n ω i j ∂μ = b n * (1 : Matrix (Fin d) (Fin d) ℝ) i j) →
      (∀ n : ℕ, ⌈Real.logb 3 (C₀ * (R + 1))⌉₊ + 4 ≤ n →
        ENNReal.ofReal ((a n - (b n)⁻¹) ^ 2) ≤ ENNReal.ofReal C *
          (∑ k ∈ Finset.Icc ⌈Real.logb 3 (C₀ * (R + 1))⌉₊ n,
              ENNReal.ofReal ((3 : ℝ) ^ (-(κ₀ * ((n : ℝ) - k)))) *
                (coarseDeviation μ c hc a b k +
                  ENNReal.ofReal (a k - (b k)⁻¹ - (a n - (b n)⁻¹))) +
            ENNReal.ofReal ((3 : ℝ) ^ (-(κ₀ * ((n : ℝ) - ⌈Real.logb 3 (C₀ * (R + 1))⌉₊)))))) ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ n₀ : ℕ, ⌈Real.logb 3 (C₀ * (R + 1))⌉₊ ≤ n₀ →
        a n₀ - (b n₀)⁻¹ ≤ ε / M →
        ∀ (c' : Ω → Edge d → ℝ) (hc' : ∀ ω e, 0 < c' ω e),
          (∀ ω e, c' ω e = c ω e / Real.sqrt (a n₀ / b n₀)) → ∀ a' b' : ℕ → ℝ,
          (∀ n i j,
            ∫ ω, triadicA c' hc' n ω i j ∂μ = a' n * (1 : Matrix (Fin d) (Fin d) ℝ) i j ∧
            ∫ ω, triadicB c' hc' n ω i j ∂μ = b' n * (1 : Matrix (Fin d) (Fin d) ℝ) i j) →
          ∀ n : ℕ, n₀ + ⌈C₁ * Real.log (2 + M)⌉₊ + 4 ≤ n →
            ENNReal.ofReal (a' n - (b' n)⁻¹) ≤ ENNReal.ofReal C₂ *
              (∑ k ∈ Finset.Icc (n₀ + ⌈C₁ * Real.log (2 + M)⌉₊) n,
                  ENNReal.ofReal ((3 : ℝ) ^ (-(κ₀ * ((n : ℝ) - k)))) *
                    (coarseDeviation μ c' hc' a' b' k +
                      ENNReal.ofReal (a' k - (b' k)⁻¹ - (a' n - (b' n)⁻¹))) +
                ENNReal.ofReal ((3 : ℝ) ^ (-(κ₀ *
                  ((n : ℝ) - (n₀ + ⌈C₁ * Real.log (2 + M)⌉₊ : ℕ))))))) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ M : ℝ, 2 ≤ M → ∃ C : ℝ,
      ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (τ : LatticeAction d μ) (c : Ω → Edge d → ℝ) (hc : ∀ ω e, 0 < c ω e)
        (m : Ω → Site d → ℝ) (cR : ℕ → Ω → Edge d → ℝ),
        (∀ e, Measurable fun ω => c ω e) → (∀ R e, Measurable fun ω => cR R ω e) →
        IsStationary τ c → HypH1 d M μ c m cR → HypH2 d γ M μ c cR →
      ∃ D : ℝ, M⁻¹ ≤ D ∧ D ≤ M ∧ ∀ L : ℕ, 2 ≤ L → ∀ z : Site d,
        ∫⁻ ω, ‖coarseA (c ω) z L (fun e _ => hc ω e) - D • (1 : Matrix (Fin d) (Fin d) ℝ)‖ₑ ∂μ +
          ∫⁻ ω, ‖coarseB (c ω) z L (fun e _ => hc ω e) -
            D⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)‖ₑ ∂μ ≤
          ENNReal.ofReal (C * (L : ℝ) ^ (-κ)) := by
  have hFR : FiniteRangeRateConcl.{u} d := finite_range_rate_provider (by omega) hWeak
  obtain ⟨κ₁, hκ₁, hT⟩ := triadic_gap_rate hd γ hγ hFR
  refine ⟨κ₁ / (1 + κ₁) / 2, by positivity, fun M hM => ?_⟩
  obtain ⟨CT, hCT⟩ := hT M hM
  have hM1 : 1 ≤ M := by linarith
  have hCp : 0 ≤ max CT 0 := le_max_right _ _
  obtain ⟨CG, hCG⟩ := general_side_rate (d := d) (by omega) (M := M) (κ := κ₁)
    (C₁ := M ^ 2 * max CT 0) hM1 hκ₁ (by positivity)
  have hCg : 0 ≤ max CG 0 := le_max_right _ _
  refine ⟨2 * d * M ^ 2 * Real.sqrt (2 * max CG 0) + (1 + M ^ 2) * max CG 0, ?_⟩
  intro Ω _ μ _ τ c hc m cR hcm hcRm hst hH1 hH2
  obtain ⟨a, b, hab, hbd, hant, hbnt, hgap⟩ := hCT μ τ c hc m cR hcm hcRm hst hH1 hH2
  have hP : (1 : ℝ) ≤ momentExp d := one_le_momentExp d
  have hmom : MomentBound μ c M 1 := momentBound_of_hypH1_c hcm hH1 zero_le_one hP
  have hpow : ∀ n : ℕ, 0 ≤ (3 : ℝ) ^ (-(κ₁ * n)) := fun n => by positivity
  have hdec : ∀ n : ℕ, a (3 ^ n) - (b (3 ^ n))⁻¹ ≤ max CT 0 * (3 : ℝ) ^ (-(κ₁ * n)) := fun n =>
    (hgap n).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hpow n))
  have hb0 : ∀ n : ℕ, 0 < b (3 ^ n) := fun n =>
    lt_of_lt_of_le (inv_pos.2 (by linarith)) (hbd (3 ^ n) (Nat.one_le_pow _ _ (by norm_num))).2.2.1
  have hinv : ∀ n : ℕ, (b (3 ^ n))⁻¹ ≤ a (3 ^ n) := fun n => by
    rw [inv_eq_one_div, div_le_iff₀ (hb0 n)]
    exact (hbd (3 ^ n) (Nat.one_le_pow _ _ (by norm_num))).2.2.2.2
  obtain ⟨D, hDl, hDu, hD⟩ := exists_limit_of_gap_decay hM1 (α := fun n => a (3 ^ n))
    (β := fun n => b (3 ^ n)) (ε := fun n => max CT 0 * (3 : ℝ) ^ (-(κ₁ * n))) hant hbnt
    (fun n => ⟨(hbd _ (Nat.one_le_pow _ _ (by norm_num))).1,
      (hbd _ (Nat.one_le_pow _ _ (by norm_num))).2.1⟩)
    (fun n => ⟨(hbd _ (Nat.one_le_pow _ _ (by norm_num))).2.2.1,
      (hbd _ (Nat.one_le_pow _ _ (by norm_num))).2.2.2.1⟩) hinv hdec
  have hM2 : 1 ≤ M ^ 2 := one_le_pow₀ hM1
  refine ⟨D, hDl, hDu, fun L hL z => ?_⟩
  have hL1 : 1 ≤ L := by omega
  have hA3 : ∀ n : ℕ, a (3 ^ n) ≤ D + M ^ 2 * max CT 0 * (3 : ℝ) ^ (-(κ₁ * n)) := fun n => by
    have h1 := (hD n).2.1
    have h2 : max CT 0 * (3 : ℝ) ^ (-(κ₁ * n)) ≤ M ^ 2 * max CT 0 * (3 : ℝ) ^ (-(κ₁ * n)) :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hCp hM2) (hpow n)
    linarith
  have hB3 : ∀ n : ℕ, b (3 ^ n) ≤ D⁻¹ + M ^ 2 * max CT 0 * (3 : ℝ) ^ (-(κ₁ * n)) := fun n => by
    have h1 := (hD n).2.2.2
    have h2 : M ^ 2 * (max CT 0 * (3 : ℝ) ^ (-(κ₁ * n))) =
        M ^ 2 * max CT 0 * (3 : ℝ) ^ (-(κ₁ * n)) := by ring
    linarith
  obtain ⟨hAside, hBside⟩ := hCG hc hcm hmom hab hbd hDl hDu hA3 hB3 L hL1
  obtain ⟨h11a, h11b⟩ := coarse_dev_le_sqrt_gap (by omega) hM1 hc hcm hmom hab hbd z hL1
  have hκ : 0 < κ₁ / (1 + κ₁) / 2 := by positivity
  have hLpos : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hs0 : 0 ≤ (L : ℝ) ^ (-(κ₁ / (1 + κ₁) / 2)) := Real.rpow_nonneg (by linarith) _
  have hs1 : (L : ℝ) ^ (-(κ₁ / (1 + κ₁) / 2)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hLpos (by linarith)
  have hsq : ((L : ℝ) ^ (-(κ₁ / (1 + κ₁) / 2))) ^ 2 = (L : ℝ) ^ (-(κ₁ / (1 + κ₁))) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    congr 1
    push_cast
    ring
  have hLpow : 0 ≤ (L : ℝ) ^ (-(κ₁ / (1 + κ₁))) := Real.rpow_nonneg (by linarith) _
  have ha' : |a L - D| ≤ max CG 0 * ((L : ℝ) ^ (-(κ₁ / (1 + κ₁) / 2))) ^ 2 := by
    rw [hsq]
    exact hAside.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hLpow)
  have hb' : |(b L)⁻¹ - D| ≤ max CG 0 * ((L : ℝ) ^ (-(κ₁ / (1 + κ₁) / 2))) ^ 2 := by
    rw [hsq]
    exact hBside.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hLpow)
  exact lintegral_coarse_sub_le_of_gap
    (fun ω => coarseA (c ω) z L (fun e _ => hc ω e))
    (fun ω => coarseB (c ω) z L (fun e _ => hc ω e)) hM1 (hbd L hL1).1 hDl hCg hs0 hs1 ha' hb'
    h11a h11b

end LatticeHC.AppA

end
