import LatticeHC.Support.AppendixA.RateProviders
import LatticeHC.Support.AppendixA.FiniteRangeFrozenForm
import LatticeHC.Support.AppendixA.CoarseFrozenForm
import LatticeHC.Frozen.WeakNormInput

/-!
# The frozen forms of `p:finite-range` and `p:coarse` as single providers

The providers in `RateProviders.lean` take the lattice weak-norm input as an explicit hypothesis
(so that they sit below it in the import DAG) and state the two propositions in an equivalent but
not literally frozen form. This module applies each provider to the weak-norm input and then
to the transcription adapter of `FiniteRangeFrozenForm`/`CoarseFrozenForm`, yielding a theorem
whose statement is the frozen statement. The frozen anchors then close by the single application
`exact finite_range_rate_frozen_provider hd` (resp. `coarse_grained_rate_frozen_provider hd γ hγ`).
-/

universe u

open MeasureTheory ProbabilityTheory LatticeProb Matrix
open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- **`p:finite-range` in the form of its frozen statement**: the provider of `RateProviders` at
the weak-norm input, converted by `finite_range_rate_of_provider` (which takes
`C(d) = max |C₀| 1` and the natural ceiling). -/
theorem finite_range_rate_frozen_provider (hd : 2 ≤ d) :
    ∃ κ C₁ : ℝ, 0 < κ ∧ κ < 1 ∧ ∀ M : ℝ, 2 ≤ M → ∃ C₂ : ℝ, ∀ R : ℝ, 0 ≤ R →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (c : Ω → Edge d → ℝ) (hc : ∀ ω e, 0 < c ω e), (∀ e, Measurable fun ω => c ω e) →
        IsFiniteRangeLaw d M R μ c →
      ∃ a b : ℕ → ℝ, (∀ n, a n ∈ Set.Icc M⁻¹ M ∧ b n ∈ Set.Icc M⁻¹ M ∧
          (∀ i j, ∫ ω, triadicA c hc n ω i j ∂μ = a n * (1 : Matrix (Fin d) (Fin d) ℝ) i j) ∧
          (∀ i j, ∫ ω, triadicB c hc n ω i j ∂μ = b n * (1 : Matrix (Fin d) (Fin d) ℝ) i j) ∧
          0 ≤ a n - (b n)⁻¹ ∧ a n - (b n)⁻¹ ≤ M) ∧ Antitone a ∧ Antitone b ∧
        ∀ n : ℕ, ⌈Real.logb 3 (C₁ * (R + 1))⌉₊ ≤ n →
          a n - (b n)⁻¹ ≤
            C₂ * (3 : ℝ) ^ (-(κ * ((n : ℝ) - ⌈Real.logb 3 (C₁ * (R + 1))⌉₊))) :=
  finite_range_rate_of_provider hd
    (AppA.finite_range_rate_provider hd (Frozen.weak_norm_input hd))

/-- **`p:coarse` in the form of its frozen statement**: the provider of `RateProviders` at the
weak-norm input, converted by `coarse_grained_rate_of_provider` (which reorders the standing
binders and splits `D ∈ [M⁻¹, M]`). -/
theorem coarse_grained_rate_frozen_provider (hd : 3 ≤ d) (γ : ℝ) (hγ : 0 < γ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ M : ℝ, 2 ≤ M → ∃ C : ℝ,
      ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (τ : LatticeAction d μ) (c : Ω → Edge d → ℝ) (m : Ω → Site d → ℝ)
        (cR : ℕ → Ω → Edge d → ℝ) (hc : ∀ ω e, 0 < c ω e),
        (∀ e, Measurable fun ω => c ω e) → (∀ x, Measurable fun ω => m ω x) →
        (∀ R e, Measurable fun ω => cR R ω e) → IsStationary τ c → (∀ ω x, 0 < m ω x) →
        (∀ R ω e, 0 < cR R ω e) → HypH1 d M μ c m cR → HypH2 d γ M μ c cR →
      ∃ D : ℝ, D ∈ Set.Icc M⁻¹ M ∧ ∀ L : ℕ, 2 ≤ L → ∀ z : Site d,
        ∫⁻ ω, ‖coarseA (c ω) z L (fun e _ => hc ω e) - D • (1 : Matrix (Fin d) (Fin d) ℝ)‖ₑ ∂μ +
            ∫⁻ ω, ‖coarseB (c ω) z L (fun e _ => hc ω e) -
              D⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)‖ₑ ∂μ ≤
          ENNReal.ofReal (C * (L : ℝ) ^ (-κ)) :=
  coarse_grained_rate_of_provider hd γ hγ
    (AppA.coarse_grained_rate_provider hd γ hγ (Frozen.weak_norm_input (by omega)))

end LatticeHC

end
