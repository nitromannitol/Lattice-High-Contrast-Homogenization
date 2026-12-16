import LatticeHC.Model
import LatticeHC.Support.AppendixA.CoarseDefs
import LatticeHC.Support.AppendixA.CoarseDuality
import LatticeHC.Support.AppendixA.CoarseEntryIntegrable
import LatticeHC.Support.AppendixA.CoarseFirstRecursion
import LatticeHC.Support.AppendixA.CoarseGeometricDecay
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
# The corrector field as a random field

A measurable random field representing the corrector `F_p = (Id − Π)p` of (e:corrector): its mean,
its energy and flux identities, zero curl and zero divergence, assembled from the corrector
lemmas.
-/

universe u

open MeasureTheory ProbabilityTheory Filter Topology LatticeProb Matrix
open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- **The corrector as a random field.** For stationary `c` with `E c_{0,j} < ∞` and
`E c_{0,j}⁻¹ < ∞`, and `p ∈ ℝ^d`, the field `F_p = (Id - Π)p` of `(e:corrector)`, read as
the random vector `F ω j = G ω j / √(c ω (0,j))` with `G` the representative of
`correctedField τ c hcm hint p ∈ L²`, satisfies: `E F_{p,j} = p_j`; the energy and flux identities
`p·A_*p = Σ_j E c_{0,j}F_j²` and `(A_*p)_j = E c_{0,j}F_j`; zero curl; and zero divergence. -/
theorem corrector_field {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (τ : LatticeAction d μ) {c : Ω → Edge d → ℝ} (hc : ∀ ω e, 0 < c ω e)
    (hcm : ∀ e, Measurable fun ω => c ω e) (hst : IsStationary τ c)
    (hint : ∀ j, Integrable (fun ω => c ω (0, j)) μ)
    (hint' : ∀ j, Integrable (fun ω => (c ω (0, j))⁻¹) μ) (p : Fin d → ℝ) :
    ∃ F : Ω → Fin d → ℝ, (∀ j, Measurable fun ω => F ω j) ∧
      (∀ j, (fun ω => Real.sqrt (c ω (0, j)) * F ω j) =ᵐ[μ]
        fun ω => (correctedField τ c hcm hint p : Ω → EuclideanSpace ℝ (Fin d)) ω j) ∧
      (∀ j, Integrable (fun ω => F ω j) μ ∧ ∫ ω, F ω j ∂μ = p j) ∧
      (∀ j, Integrable (fun ω => c ω (0, j) * F ω j ^ 2) μ ∧
        Integrable (fun ω => c ω (0, j) * F ω j) μ) ∧
      (∀ j, ∫ ω, c ω (0, j) * F ω j ∂μ = (effConductivity τ c hcm hint *ᵥ p) j) ∧
      p ⬝ᵥ (effConductivity τ c hcm hint *ᵥ p) = ∑ j, ∫ ω, c ω (0, j) * F ω j ^ 2 ∂μ ∧
      (∀ i j : Fin d, ∀ᵐ ω ∂μ,
        F (τ.act (unit i) ω) j - F ω j = F (τ.act (unit j) ω) i - F ω i) ∧
      ∀ᵐ ω ∂μ, ∑ j, (c ω (0, j) * F ω j - c ω (-unit j, j) * F (τ.act (-unit j) ω) j) = 0 := by
  obtain ⟨F, hFm, hF⟩ := exists_corrector_field τ hc hcm hint p
  have hI := corrector_integrable τ hc hcm hint p hint' hFm hF
  obtain ⟨hfl, hen⟩ := corrector_flux τ hc hcm hint p hF
  exact ⟨F, hFm, hF, fun j => ⟨(hI j).1, corrector_mean τ hc hcm hint p hint' hF j⟩,
    fun j => ⟨(hI j).2.1, (hI j).2.2⟩, hfl, hen, corrector_curl τ hc hcm hint p hF,
    corrector_div τ hc hcm hint p hst hFm hF⟩

end LatticeHC

end
