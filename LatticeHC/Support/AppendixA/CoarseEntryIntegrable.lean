import LatticeHC.Model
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
import LatticeHC.Support.AppendixA.CoefficientUpper
import LatticeHC.Support.AppendixA.CoefficientUpperB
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

/-!
# Integrability of the entries of the coarse-grained matrices

The entries of `A_□` and `B_□` are integrable under a first-moment bound: they are measurable
functions of the conductances on the cube (`measurable_coarseAR`) and dominated by the face-weighted
means of `c` and `c⁻¹`.
-/

open MeasureTheory ProbabilityTheory Filter Topology LatticeProb Matrix
open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- A measurable random variable dominated by a finite face-weighted sum of integrable
variables is integrable. -/
lemma integrable_of_measurable_of_le_weighted_sum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : Ω → ℝ} {g : Ω → Edge d → ℝ} (hF : Measurable F) (z : Site d) (L : ℕ)
    (hg : ∀ e, Integrable (fun ω => g ω e) μ)
    (hle : ∀ ω, ‖F ω‖ ≤ ∑ j, ((L : ℝ) ^ d)⁻¹ *
      ∑ e ∈ (edgesOf z L).filter (fun e => e.2 = j), faceWeight z L e * g ω e) :
    Integrable F μ := by
  refine Integrable.mono' ?_ hF.aestronglyMeasurable (Filter.Eventually.of_forall hle)
  refine integrable_finsetSum _ fun j _ => (integrable_finsetSum _ fun e _ => ?_).const_mul _
  exact (hg e).const_mul _

/-- **Integrability of the entries** of `A_□`, `B_□` under a first-moment bound: the entries
are measurable (`measurable_coarseAR`) and dominated by `‖A_□‖ ≤ Σ_j Λ_j`, a face-weighted
average of the `c_e` (resp. `c_e⁻¹`), which are integrable. -/
theorem integrable_coarse_entry {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M : ℝ} {c : Ω → Edge d → ℝ} (hc : ∀ ω e, 0 < c ω e)
    (hcm : ∀ e, Measurable fun ω => c ω e) (hmom : MomentBound μ c M 1) (z : Site d) {L : ℕ}
    (i j : Fin d) :
    Integrable (fun ω => coarseA (c ω) z L (fun e _ => hc ω e) i j) μ ∧
      Integrable (fun ω => coarseB (c ω) z L (fun e _ => hc ω e) i j) μ := by
  have hrestr : Measurable fun ω => fun e : edgesOf z L => c ω e.1 :=
    measurable_pi_lambda _ fun e => hcm e.1
  constructor
  · have hmeas : Measurable fun ω => coarseA (c ω) z L (fun e _ => hc ω e) i j := by
      have heq : (fun ω => coarseA (c ω) z L (fun e _ => hc ω e) i j) =
          fun ω => coarseAR z L (fun e : edgesOf z L => c ω e.1) i j :=
        funext fun ω => by rw [coarseA_eq_coarseAR (c ω) (hc ω) z L]
      rw [heq]
      exact (measurable_coarseAR z L i j).comp hrestr
    refine integrable_of_measurable_of_le_weighted_sum hmeas z L
      (fun e => (integrable_of_momentBound hc hcm hmom e).1) fun ω => ?_
    exact (abs_entry_le_l2_opNorm _ i j).trans
      (norm_coarseA_le (c ω) z L fun e _ => hc ω e)
  · have hmeas : Measurable fun ω => coarseB (c ω) z L (fun e _ => hc ω e) i j := by
      have heq : (fun ω => coarseB (c ω) z L (fun e _ => hc ω e) i j) =
          fun ω => coarseBR z L (fun e : edgesOf z L => c ω e.1) i j :=
        funext fun ω => by rw [coarseB_eq_coarseBR (c ω) (hc ω) z L]
      rw [heq]
      exact (measurable_coarseBR z L i j).comp hrestr
    refine integrable_of_measurable_of_le_weighted_sum (g := fun ω e => (c ω e)⁻¹) hmeas z L
      (fun e => (integrable_of_momentBound hc hcm hmom e).2.1) fun ω => ?_
    exact (abs_entry_le_l2_opNorm _ i j).trans
      (norm_coarseB_le (c ω) z L fun e _ => hc ω e)

/-- **Every entry of `A_{□_n}` and `B_{□_n}` is integrable under the hypotheses of
`p:finite-range`.** In particular the off-diagonal identities `E A_{ij} = 0` of the frozen
conclusion are honest Bochner integrals, not the junk value `0` of a non-integrable entry; this is
the reason the frozen statement needs no separate integrability hypothesis. -/
theorem integrable_coarse_entry_of_isFiniteRangeLaw {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M R : ℝ} {c : Ω → Edge d → ℝ} (hc : ∀ ω e, 0 < c ω e)
    (hcm : ∀ e, Measurable fun ω => c ω e) (h : IsFiniteRangeLaw d M R μ c)
    (n : ℕ) (i j : Fin d) :
    Integrable (fun ω => triadicA c hc n ω i j) μ ∧
      Integrable (fun ω => triadicB c hc n ω i j) μ := by
  have hP : (1 : ℝ) ≤ momentExp d := one_le_momentExp d
  have hmom := momentBound_of_isFiniteRangeLaw hcm h zero_le_one hP
  exact integrable_coarse_entry hc hcm hmom 0 i j

end LatticeHC

end
