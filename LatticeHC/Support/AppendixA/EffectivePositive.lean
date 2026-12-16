import LatticeHC.Model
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
import LatticeHC.Support.AppendixA.ExpectedCubeForms
import LatticeHC.Support.AppendixA.FaceWeight
import LatticeHC.Support.AppendixA.FiniteRangeTransfer
import LatticeHC.Support.AppendixA.HarmonicCoordinate
import LatticeHC.Support.AppendixA.HypMoments
import LatticeHC.Support.AppendixA.MeanProduct
import LatticeHC.Support.AppendixA.PartitionAverageA
import LatticeHC.Support.AppendixA.PartitionAverageB
import LatticeHC.Support.AppendixA.Sandwich
import LatticeHC.Support.AppendixA.UniverseReduction

/-!
# The effective conductivity is positive definite

`p·A_*p > 0` for `p ≠ 0` (proof of `l:diffusivity`): `p·A_*p = Σ_j E c_{0,j}F_j²`, and if
the term of a coordinate with `p_j ≠ 0` vanished, `F_j` would vanish almost surely, contradicting
`E F_j = p_j`.
-/

universe u

open MeasureTheory ProbabilityTheory Filter Topology LatticeProb Matrix
open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- **`A_*` is positive definite** (proof of `l:diffusivity`). From `corrector_field`:
`p·A_*p = Σ_j E c_{0,j}F_j²` and `E F_j = p_j`; if `p ≠ 0` some `p_j ≠ 0`, and
`E c_{0,j}F_j² = 0` would force `F_j = 0` a.s. (`c > 0`) hence `p_j = 0`. -/
theorem effConductivity_form_pos {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (τ : LatticeAction d μ) {c : Ω → Edge d → ℝ}
    (hc : ∀ ω e, 0 < c ω e) (hcm : ∀ e, Measurable fun ω => c ω e) (hst : IsStationary τ c)
    (hint : ∀ j, Integrable (fun ω => c ω (0, j)) μ)
    (hint' : ∀ j, Integrable (fun ω => (c ω (0, j))⁻¹) μ) {p : Fin d → ℝ} (hp : p ≠ 0) :
    0 < p ⬝ᵥ (effConductivity τ c hcm hint *ᵥ p) := by
  obtain ⟨F, -, -, hmean, hI, -, hen, -, -⟩ := corrector_field τ hc hcm hst hint hint' p
  obtain ⟨j, hj⟩ : ∃ j, p j ≠ 0 := Function.ne_iff.1 hp
  have hterm : ∀ k ω, 0 ≤ c ω (0, k) * F ω k ^ 2 := fun k ω => by
    have := hc ω (0, k)
    positivity
  have hnn : ∀ k, 0 ≤ ∫ ω, c ω (0, k) * F ω k ^ 2 ∂μ := fun k => integral_nonneg (hterm k)
  have hle : ∫ ω, c ω (0, j) * F ω j ^ 2 ∂μ ≤ ∑ k, ∫ ω, c ω (0, k) * F ω k ^ 2 ∂μ :=
    Finset.single_le_sum (fun k _ => hnn k) (Finset.mem_univ j)
  have hpos : 0 < ∫ ω, c ω (0, j) * F ω j ^ 2 ∂μ := by
    rcases (hnn j).lt_or_eq with h | h
    · exact h
    · exfalso
      have h0 := (integral_eq_zero_iff_of_nonneg (hterm j) (hI j).1).1 h.symm
      have hF0 : ∀ᵐ ω ∂μ, F ω j = 0 := by
        filter_upwards [h0] with ω hω
        have hcj := hc ω (0, j)
        have : c ω (0, j) * F ω j ^ 2 = 0 := hω
        rcases mul_eq_zero.1 this with h1 | h1
        · exact absurd h1 hcj.ne'
        · exact pow_eq_zero_iff (two_ne_zero) |>.1 h1
      have hint0 : ∫ ω, F ω j ∂μ = 0 := by
        rw [integral_congr_ae hF0]
        simp
      exact hj ((hmean j).2.symm.trans hint0)
  rw [hen]
  linarith

end LatticeHC

end
