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
# The effective conductivity is D Id

The provider of `l:diffusivity`: if `D` satisfies the rate (e:coarse-main)
for some `κ > 0`, then `A_* = D Id`. Comparing the corrector with the Dirichlet and Neumann
optimizers gives `p·A_*p ≤ E p·A_□p` and `p·A_*p ≤ E q·B_□q` with `q = A_*p`; letting the side of
the cube tend to infinity gives `A_* ⪯ D` and `A_*⁻¹ ⪯ D⁻¹`.
-/

universe u

open MeasureTheory ProbabilityTheory Filter Topology LatticeProb Matrix
open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- **`effective_conductivity`**, the provider, with exactly the frozen type (it has no external
hypothesis). Assembly: `d = 0` is trivial (`Matrix (Fin 0) (Fin 0) ℝ` is a subsingleton). For
`d ≥ 1`: `M ≥ 0` and the first-moment bound from (H1) (`momentBound_of_hypH1_c`); `hint` from
`integrable_of_momentBound`; `A_*` is symmetric and positive definite
(`effConductivity_form_pos`); `effConductivity_le_mean_coarse` and
`integral_form_le_of_lintegral_norm_sub_le` with the rate `hrate` (`z = 0`) give, for every
`L ≥ 2`, `p·A_*p ≤ (D + C⁺L^{-κ})|p|²` and `p·A_*p ≤ (D⁻¹ + C⁺L^{-κ})|A_*p|²`; let `L → ∞`;
then `eq_smul_one_of_quadratic_bounds`. -/
theorem effective_conductivity_provider {d : ℕ} (M : ℝ) {Ω : Type u} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (τ : LatticeAction d μ)
    (c : Ω → Edge d → ℝ) (hc : ∀ ω e, 0 < c ω e) (m : Ω → Site d → ℝ)
    (cR : ℕ → Ω → Edge d → ℝ) (hcm : ∀ e, Measurable fun ω => c ω e)
    (hst : IsStationary τ c) (hH1 : HypH1 d M μ c m cR) (D κ C : ℝ) (hκ : 0 < κ)
    (hrate : ∀ L : ℕ, 2 ≤ L → ∀ z : Site d,
      ∫⁻ ω, ‖coarseA (c ω) z L (fun e _ => hc ω e) - D • (1 : Matrix (Fin d) (Fin d) ℝ)‖ₑ ∂μ +
        ∫⁻ ω, ‖coarseB (c ω) z L (fun e _ => hc ω e) -
          D⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)‖ₑ ∂μ ≤
        ENNReal.ofReal (C * (L : ℝ) ^ (-κ))) :
    ∃ hint : ∀ j, Integrable (fun ω => c ω (0, j)) μ,
      effConductivity τ c hcm hint = D • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨fun j => Fin.elim0 j, Subsingleton.elim _ _⟩
  have hP : (1 : ℝ) ≤ momentExp d := one_le_momentExp d
  have hmom : MomentBound μ c M 1 := momentBound_of_hypH1_c hcm hH1 zero_le_one hP
  have hint : ∀ j, Integrable (fun ω => c ω (0, j)) μ := fun j =>
    (integrable_of_momentBound hc hcm hmom (0, j)).1
  have hint' : ∀ j, Integrable (fun ω => (c ω (0, j))⁻¹) μ := fun j =>
    (integrable_of_momentBound hc hcm hmom (0, j)).2.1
  refine ⟨hint, ?_⟩
  set S := effConductivity τ c hcm hint with hS
  have hSsymm : S.IsSymm := effConductivity_isSymm τ hcm hint
  have hpos : ∀ p : Fin d → ℝ, p ≠ 0 → 0 < p ⬝ᵥ (S *ᵥ p) := fun p hp =>
    effConductivity_form_pos τ hc hcm hst hint hint' hp
  have hCp : 0 ≤ max C 0 := le_max_right _ _
  have hLim : ∀ L : ℕ, 2 ≤ L → 0 ≤ max C 0 * (L : ℝ) ^ (-κ) := fun L _ => by positivity
  have hA : ∀ L : ℕ, 2 ≤ L → ∫⁻ ω, ‖coarseA (c ω) 0 L (fun e _ => hc ω e) -
      D • (1 : Matrix (Fin d) (Fin d) ℝ)‖ₑ ∂μ ≤ ENNReal.ofReal (max C 0 * (L : ℝ) ^ (-κ)) := by
    intro L hL
    refine le_trans le_self_add ((hrate L hL 0).trans (ENNReal.ofReal_le_ofReal ?_))
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hB : ∀ L : ℕ, 2 ≤ L → ∫⁻ ω, ‖coarseB (c ω) 0 L (fun e _ => hc ω e) -
      D⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)‖ₑ ∂μ ≤ ENNReal.ofReal (max C 0 * (L : ℝ) ^ (-κ)) := by
    intro L hL
    refine le_trans le_add_self ((hrate L hL 0).trans (ENNReal.ofReal_le_ofReal ?_))
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have h1 : ∀ p : Fin d → ℝ, p ⬝ᵥ (S *ᵥ p) ≤ D * (p ⬝ᵥ p) := by
    intro p
    refine le_of_forall_add_rpow_neg (K := max C 0 * (p ⬝ᵥ p)) hκ fun L hL => ?_
    have hL1 : 1 ≤ L := by omega
    have h3 := (effConductivity_le_mean_coarse τ hc hcm hst hmom hint hL1 p).1
    have h4 := integral_form_le_of_lintegral_norm_sub_le
      (fun ω => coarseA (c ω) 0 L (fun e _ => hc ω e))
      (fun i j => (integrable_coarse_entry hc hcm hmom 0 i j).1) (hLim L hL) (hA L hL) p
    calc p ⬝ᵥ (S *ᵥ p) ≤ _ := h3
      _ ≤ _ := h4
      _ = D * (p ⬝ᵥ p) + max C 0 * (p ⬝ᵥ p) * (L : ℝ) ^ (-κ) := by ring
  have hDpos : 0 < D := by
    have hp0 : (Pi.single ⟨0, hd⟩ 1 : Fin d → ℝ) ≠ 0 := by
      intro h
      have := congrFun h ⟨0, hd⟩
      simp at this
    have h5 := hpos _ hp0
    have h6 := h1 (Pi.single ⟨0, hd⟩ 1)
    have h7 : ((Pi.single ⟨0, hd⟩ 1 : Fin d → ℝ) ⬝ᵥ (Pi.single ⟨0, hd⟩ 1)) = 1 := by simp
    rw [h7] at h6
    linarith
  have h2 : ∀ p : Fin d → ℝ, p ⬝ᵥ (S *ᵥ p) ≤ D⁻¹ * ((S *ᵥ p) ⬝ᵥ (S *ᵥ p)) := by
    intro p
    refine le_of_forall_add_rpow_neg (K := max C 0 * ((S *ᵥ p) ⬝ᵥ (S *ᵥ p))) hκ fun L hL => ?_
    have hL1 : 1 ≤ L := by omega
    have h3 := (effConductivity_le_mean_coarse τ hc hcm hst hmom hint hL1 p).2
    have h4 := integral_form_le_of_lintegral_norm_sub_le
      (fun ω => coarseB (c ω) 0 L (fun e _ => hc ω e))
      (fun i j => (integrable_coarse_entry hc hcm hmom 0 i j).2) (hLim L hL) (hB L hL)
      (S *ᵥ p)
    calc p ⬝ᵥ (S *ᵥ p) ≤ _ := h3
      _ ≤ _ := h4
      _ = D⁻¹ * ((S *ᵥ p) ⬝ᵥ (S *ᵥ p)) +
            max C 0 * ((S *ᵥ p) ⬝ᵥ (S *ᵥ p)) * (L : ℝ) ^ (-κ) := by ring
  exact eq_smul_one_of_quadratic_bounds hDpos hSsymm hpos h1 h2

/-- **`l:diffusivity` in the form of its frozen statement**: under the
hypotheses of `p:coarse`, every `D ∈ [M⁻¹, M]` satisfying (e:coarse-main) is the effective
conductivity. The hypotheses of `p:coarse` that the proof does not use are kept, so that the frozen
statement applies this theorem to all of its binders. -/
theorem effective_conductivity_of_coarse_rate {d : ℕ} (_hd : 3 ≤ d) (γ : ℝ) (_hγ : 0 < γ)
    (M : ℝ) (_hM : 2 ≤ M) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (τ : LatticeAction d μ) (c : Ω → Edge d → ℝ) (m : Ω → Site d → ℝ)
    (cR : ℕ → Ω → Edge d → ℝ) (hc : ∀ ω e, 0 < c ω e) (hcm : ∀ e, Measurable fun ω => c ω e)
    (_hmm : ∀ x, Measurable fun ω => m ω x) (_hcRm : ∀ R e, Measurable fun ω => cR R ω e)
    (hst : IsStationary τ c) (_hm : ∀ ω x, 0 < m ω x) (_hcR : ∀ R ω e, 0 < cR R ω e)
    (h1 : HypH1 d M μ c m cR) (_h2 : HypH2 d γ M μ c cR) (D : ℝ) (_hD : D ∈ Set.Icc M⁻¹ M)
    (κ C : ℝ) (hκ : 0 < κ)
    (hrate : ∀ L : ℕ, 2 ≤ L → ∀ z : Site d,
      ∫⁻ ω, ‖coarseA (c ω) z L (fun e _ => hc ω e) - D • (1 : Matrix (Fin d) (Fin d) ℝ)‖ₑ ∂μ +
          ∫⁻ ω, ‖coarseB (c ω) z L (fun e _ => hc ω e) -
            D⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)‖ₑ ∂μ ≤
        ENNReal.ofReal (C * (L : ℝ) ^ (-κ))) :
    ∃ hint : ∀ j, Integrable (fun ω => c ω (0, j)) μ,
      effConductivity τ c hcm hint = D • (1 : Matrix (Fin d) (Fin d) ℝ) :=
  effective_conductivity_provider M μ τ c hc m cR hcm hst h1 D κ C hκ hrate

end LatticeHC

end
