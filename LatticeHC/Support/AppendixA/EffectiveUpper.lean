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
# The effective conductivity lies below the expected coarse-grained matrices

`p·A_*p ≤ E p·A_□p` and `p·A_*p ≤ E q·B_□q` with `q = A_*p` (proof of `l:diffusivity`):
test the Dirichlet minimization defining `A_□` against the harmonic coordinate, and the Neumann
maximization defining `B_□` with the harmonic coordinate itself, and take expectations with the
stationary identities of the corrector.
-/

universe u

open MeasureTheory ProbabilityTheory Filter Topology LatticeProb Matrix
open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- A bilinear form `ω ↦ p · M(ω) q` of a random matrix `M` with integrable entries is
integrable. -/
theorem integrable_dotProduct_mulVec_of_entries {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {M : Ω → Matrix (Fin d) (Fin d) ℝ} (hM : ∀ i j, Integrable (fun ω => M ω i j) μ)
    (p q : Fin d → ℝ) : Integrable (fun ω => p ⬝ᵥ (M ω *ᵥ q)) μ := by
  simp only [dotProduct, Matrix.mulVec]
  exact integrable_finsetSum _ fun i _ =>
    (integrable_finsetSum _ fun j _ => (hM i j).mul_const (q j)).const_mul (p i)

/-- **`A_* ⪯ E A_□` and `A_* ⪯ A_* (E B_□) A_*`** (proof of `l:diffusivity`): for every cube
`{0,…,L}^d`, `L ≥ 1`, and every `p`,
`p·A_*p ≤ E p·A_□ p` and `p·A_*p ≤ E q·B_□ q` with `q = A_*p`. Route: `F` from `corrector_field`
(`hint'` from `integrable_of_momentBound`), `v` from `harmonic_coordinate`;
`two_mul_cubeBilin_le_coarseA` pointwise (`v ω` is harmonic on the interior, a.s.):
`2 ℰ_□(p·x, v) ≤ p·A p + ℰ_□(v)`, and `q·B q ≥ 2q·𝒢_□(v) - ℰ_□(v)` (spec of `coarseB` tested with
`v ω`). Integrate (entries of `A_□, B_□` integrable by `integrable_coarse_entry`; the terms of `v`
are integrable) and compute the expectations with the identities of `corrector_field`:
`E ℰ_□(v) = p·A_*p`, `E ℰ_□(p·x, v) = Σ_j p_j (A_*p)_j = p·A_*p`, `E q·𝒢_□(v) = q·p`; so
`2p·A_*p ≤ E p·Ap + p·A_*p` and `2q·p - p·A_*p = p·A_*p ≤ E q·Bq` with `q = A_*p`. -/
theorem effConductivity_le_mean_coarse {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (τ : LatticeAction d μ) {M : ℝ} {c : Ω → Edge d → ℝ}
    (hc : ∀ ω e, 0 < c ω e) (hcm : ∀ e, Measurable fun ω => c ω e) (hst : IsStationary τ c)
    (hmom : MomentBound μ c M 1) (hint : ∀ j, Integrable (fun ω => c ω (0, j)) μ) {L : ℕ}
    (hL : 1 ≤ L) (p : Fin d → ℝ) :
    p ⬝ᵥ (effConductivity τ c hcm hint *ᵥ p) ≤
        ∫ ω, p ⬝ᵥ (coarseA (c ω) 0 L (fun e _ => hc ω e) *ᵥ p) ∂μ ∧
      p ⬝ᵥ (effConductivity τ c hcm hint *ᵥ p) ≤
        ∫ ω, (effConductivity τ c hcm hint *ᵥ p) ⬝ᵥ
          (coarseB (c ω) 0 L (fun e _ => hc ω e) *ᵥ (effConductivity τ c hcm hint *ᵥ p)) ∂μ := by
  have hint' : ∀ j, Integrable (fun ω => (c ω (0, j))⁻¹) μ := fun j =>
    (integrable_of_momentBound hc hcm hmom (0, j)).2.1
  obtain ⟨F, hFm, -, hFmean, hFint, hFflux, hFen, hcurl, hdiv⟩ :=
    corrector_field τ hc hcm hst hint hint' p
  obtain ⟨v, -, hvgrad, hvharm⟩ := harmonic_coordinate τ hst hFm hcurl hdiv
  obtain ⟨I1, I2, I3, V1, V2, V3⟩ := expected_cube_forms τ hst (fun j => (hFint j).1)
    (fun j => (hFint j).2) (fun j => (hFmean j).1) hvgrad hL p
    (effConductivity τ c hcm hint *ᵥ p)
  have hA : ∀ i j, Integrable (fun ω => coarseA (c ω) 0 L (fun e _ => hc ω e) i j) μ :=
    fun i j => (integrable_coarse_entry hc hcm hmom 0 i j).1
  have hB : ∀ i j, Integrable (fun ω => coarseB (c ω) 0 L (fun e _ => hc ω e) i j) μ :=
    fun i j => (integrable_coarse_entry hc hcm hmom 0 i j).2
  have hE1 : ∫ ω, cubeEnergy (c ω) 0 L (v ω) ∂μ =
      p ⬝ᵥ (effConductivity τ c hcm hint *ᵥ p) := V1.trans hFen.symm
  have hE2 : ∫ ω, cubeBilin (c ω) 0 L (affine p) (v ω) ∂μ =
      p ⬝ᵥ (effConductivity τ c hcm hint *ᵥ p) := by
    rw [V2]
    exact Finset.sum_congr rfl fun j _ => by rw [hFflux j]
  have hE3 : ∫ ω, (effConductivity τ c hcm hint *ᵥ p) ⬝ᵥ cubeMeanGrad 0 L (v ω) ∂μ =
      (effConductivity τ c hcm hint *ᵥ p) ⬝ᵥ p := by
    rw [V3]
    exact Finset.sum_congr rfl fun j _ => by rw [(hFmean j).2]
  have hQA := integrable_dotProduct_mulVec_of_entries hA p p
  have hQB := integrable_dotProduct_mulVec_of_entries hB (effConductivity τ c hcm hint *ᵥ p)
    (effConductivity τ c hcm hint *ᵥ p)
  refine ⟨?_, ?_⟩
  · have hP : ∀ᵐ ω ∂μ, 2 * cubeBilin (c ω) 0 L (affine p) (v ω) ≤
        p ⬝ᵥ (coarseA (c ω) 0 L (fun e _ => hc ω e) *ᵥ p) + cubeEnergy (c ω) 0 L (v ω) := by
      filter_upwards [hvharm] with ω hω
      exact two_mul_cubeBilin_le_coarseA (c ω) 0 L (fun e _ => hc ω e) p (v ω)
        fun x _ _ => hω x
    have hS : Integrable (fun ω => p ⬝ᵥ (coarseA (c ω) 0 L (fun e _ => hc ω e) *ᵥ p) +
        cubeEnergy (c ω) 0 L (v ω)) μ := hQA.add I1
    have h1 := integral_mono_ae (I2.const_mul 2) hS hP
    rw [integral_const_mul, hE2, integral_add hQA I1, hE1] at h1
    linarith
  · have hQ : ∀ ω, 2 * ((effConductivity τ c hcm hint *ᵥ p) ⬝ᵥ cubeMeanGrad 0 L (v ω)) -
        cubeEnergy (c ω) 0 L (v ω) ≤ (effConductivity τ c hcm hint *ᵥ p) ⬝ᵥ
          (coarseB (c ω) 0 L (fun e _ => hc ω e) *ᵥ (effConductivity τ c hcm hint *ᵥ p)) :=
      fun ω => ((coarseB_spec (c ω) 0 L (fun e _ => hc ω e)).2
        (effConductivity τ c hcm hint *ᵥ p)).2 ⟨v ω, rfl⟩
    have hD : Integrable (fun ω => 2 * ((effConductivity τ c hcm hint *ᵥ p) ⬝ᵥ
        cubeMeanGrad 0 L (v ω)) - cubeEnergy (c ω) 0 L (v ω)) μ := (I3.const_mul 2).sub I1
    have h2 := integral_mono_ae hD hQB (Filter.Eventually.of_forall hQ)
    rw [integral_sub (I3.const_mul 2) I1, integral_const_mul, hE3, hE1] at h2
    rw [dotProduct_comm (effConductivity τ c hcm hint *ᵥ p) p] at h2
    linarith

end LatticeHC

end
