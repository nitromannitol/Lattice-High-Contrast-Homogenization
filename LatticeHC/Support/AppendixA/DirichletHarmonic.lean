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
# The Dirichlet inequality against a harmonic function

For `v` harmonic at the vertices of a lattice cube off its vertex boundary, `2 ℰ_□(p·x, v) ≤ p·A_□p
+ ℰ_□(v)` (used in the proof of `l:diffusivity`): expand the nonnegative energy of `u − v`
for the Dirichlet minimizer `u`, and replace `ℰ_□(u, v)` by `ℰ_□(p·x, v)` because `u − p·x` vanishes
on the vertex boundary.
-/

open MeasureTheory ProbabilityTheory Filter Topology LatticeProb Matrix
open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- The face weight of every edge is nonnegative. -/
theorem faceWeight_nonneg (z : Site d) (L : ℕ) (e : Edge d) : 0 ≤ faceWeight z L e :=
  pow_nonneg (by norm_num) _

/-- The bilinear energy is additive in its first slot, in subtraction form. -/
theorem cubeBilin_sub_left (c : Edge d → ℝ) (z : Site d) (L : ℕ) (u w v : Site d → ℝ) :
    cubeBilin c z L (fun x => u x - w x) v = cubeBilin c z L u v - cubeBilin c z L w v := by
  unfold cubeBilin
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun e _ => by ring

/-- The expansion `ℰ_□(u - v) = ℰ_□(u) - 2 ℰ_□(u, v) + ℰ_□(v)`. -/
theorem cubeEnergy_sub_eq (c : Edge d → ℝ) (z : Site d) (L : ℕ) (u v : Site d → ℝ) :
    cubeEnergy c z L (fun x => u x - v x) =
      cubeEnergy c z L u - 2 * cubeBilin c z L u v + cubeEnergy c z L v := by
  unfold cubeEnergy cubeBilin
  have h : ∑ e ∈ edgesOf z L, faceWeight z L e * c e *
        ((u e.tgt - v e.tgt) - (u e.src - v e.src)) ^ 2 =
      ∑ e ∈ edgesOf z L, faceWeight z L e * c e * (u e.tgt - u e.src) ^ 2 -
        2 * ∑ e ∈ edgesOf z L, faceWeight z L e * c e *
          ((u e.tgt - u e.src) * (v e.tgt - v e.src)) +
        ∑ e ∈ edgesOf z L, faceWeight z L e * c e * (v e.tgt - v e.src) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => by ring
  rw [h]
  ring

/-- **The Dirichlet inequality against a harmonic function**: for `v` harmonic in the
interior, `2 ℰ_□(p·x, v) ≤ p·A_□ p + ℰ_□(v)`. Route: with the minimizer `u` (`coarseA_spec`),
`0 ≤ ℰ_□(u - v) = p·A p - 2ℰ_□(u, v) + ℰ_□(v)` and `ℰ_□(u, v) = ℰ_□(p·x, v)` by
`cubeBilin_eq_zero_of_harmonic` applied to `u - p·x`. (The Neumann side needs no lemma:
`q·B q ≥ 2q·𝒢_□(v) - ℰ_□(v)` is the spec of `coarseB` tested with `v`.) -/
theorem two_mul_cubeBilin_le_coarseA (c : Edge d → ℝ) (z : Site d) (L : ℕ)
    (hc : ∀ e ∈ edgesOf z L, 0 < c e) (p : Fin d → ℝ) (v : Site d → ℝ)
    (hv : ∀ x ∈ latticeCube z L, x ∉ vertexBoundary z L → condLaplacian c v x = 0) :
    2 * cubeBilin c z L (affine p) v ≤
      p ⬝ᵥ (coarseA c z L hc *ᵥ p) + cubeEnergy c z L v := by
  classical
  obtain ⟨u, hu, hE⟩ := (coarseA_spec c z L hc).2 p |>.1
  have hw : ∀ x ∈ vertexBoundary z L, (fun x => u x - affine p x) x = 0 := fun x hx => by
    simp only [hu x hx, sub_self]
  have h0 := cubeBilin_eq_zero_of_harmonic c z L _ v hw hv
  rw [cubeBilin_sub_left] at h0
  have h1 := cubeEnergy_nonneg c z L hc (fun x => u x - v x)
  rw [cubeEnergy_sub_eq, ← hE] at h1
  linarith

end LatticeHC

end
