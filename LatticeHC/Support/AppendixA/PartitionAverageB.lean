import LatticeHC.Model
import LatticeHC.Support.Lattice.Membership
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
import LatticeHC.Support.AppendixA.PartitionCalculus
import LatticeHC.Support.AppendixA.Sandwich

/-!
# Subadditivity of B over a partition into cubes

If the unit cells of a lattice cube are partitioned into the cells of smaller cubes, then `q·B q` is
at most the volume-weighted average of the tiles' `q·B q` (proof of `p:coarse`): the dual
functional of the maximizer splits over the tiles, because face weights are cell counts.
-/

open MeasureTheory ProbabilityTheory Filter Topology LatticeProb Matrix
open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- Factoring `L^{-d}` out of the mean-gradient pairing writes `2 q · 𝒢_□(u) - ℰ_□(u)` as `L^{-d}`
times the face-weighted sum over the edges of `□` of the edgewise objective. -/
private lemma objective_eq_inv_mul_weighted_sum (c : Edge d → ℝ) (z : Site d) (L : ℕ)
    (q : Fin d → ℝ) (u : Site d → ℝ) :
    2 * (q ⬝ᵥ cubeMeanGrad z L u) - cubeEnergy c z L u =
      ((L : ℝ) ^ d)⁻¹ * ∑ e ∈ edgesOf z L, faceWeight z L e *
        (2 * q e.2 * (u e.tgt - u e.src) - c e * (u e.tgt - u e.src) ^ 2) := by
  have hdot : q ⬝ᵥ cubeMeanGrad z L u = ((L : ℝ) ^ d)⁻¹ * ∑ e ∈ edgesOf z L,
      q e.2 * (faceWeight z L e * (u e.tgt - u e.src)) := by
    rw [dotProduct, ← Finset.sum_fiberwise (edgesOf z L) (fun e => e.2)
      (fun e => q e.2 * (faceWeight z L e * (u e.tgt - u e.src))), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [cubeMeanGrad]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [(Finset.mem_filter.1 he).2]
    ring
  have hsum : ∑ e ∈ edgesOf z L, faceWeight z L e *
        (2 * q e.2 * (u e.tgt - u e.src) - c e * (u e.tgt - u e.src) ^ 2) =
      2 * ∑ e ∈ edgesOf z L, q e.2 * (faceWeight z L e * (u e.tgt - u e.src)) -
        ∑ e ∈ edgesOf z L, faceWeight z L e * c e * (u e.tgt - u e.src) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun e _ => by ring
  rw [hdot, cubeEnergy, hsum]
  ring

/-- **Subadditivity over a partition**, `B_□`: split the dual functional of any `u` on
`Z + {0,…,L}^d` over the tiles (`faceWeight_eq_cell_count`). -/
theorem coarseB_le_partition_average (c : Edge d → ℝ) (hc : ∀ e, 0 < c e) {ι : Type*}
    [Fintype ι] (Z : Site d) {L : ℕ} (hL : 1 ≤ L) (z : ι → Site d) (l : ι → ℕ)
    (hl : ∀ i, 1 ≤ l i)
    (hcov : ∀ x : Site d, x ∈ cubeCells Z L ↔ ∃ i, x ∈ cubeCells (z i) (l i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (cubeCells (z i) (l i)) (cubeCells (z j) (l j)))
    (q : Fin d → ℝ) :
    q ⬝ᵥ (coarseB c Z L (fun e _ => hc e) *ᵥ q) ≤ ((L : ℝ) ^ d)⁻¹ *
      ∑ i, (l i : ℝ) ^ d * (q ⬝ᵥ (coarseB c (z i) (l i) (fun e _ => hc e) *ᵥ q)) := by
  obtain ⟨u, hu⟩ := ((coarseB_spec c Z L (fun e _ => hc e)).2 q).1
  have hL' : (0 : ℝ) ≤ ((L : ℝ) ^ d)⁻¹ := (inv_pos.2 (pow_pos (Nat.cast_pos.2 hL) d)).le
  rw [hu, objective_eq_inv_mul_weighted_sum,
    sum_weighted_edgesOf_partition Z z l hcov hdisj]
  refine mul_le_mul_of_nonneg_left ?_ hL'
  refine Finset.sum_le_sum fun i _ => ?_
  have hli : (l i : ℝ) ^ d ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (by have := hl i; omega))
  have hobj := objective_eq_inv_mul_weighted_sum c (z i) (l i) q u
  have hi : ∑ e ∈ edgesOf (z i) (l i), faceWeight (z i) (l i) e *
        (2 * q e.2 * (u e.tgt - u e.src) - c e * (u e.tgt - u e.src) ^ 2) =
      (l i : ℝ) ^ d * (2 * (q ⬝ᵥ cubeMeanGrad (z i) (l i) u) - cubeEnergy c (z i) (l i) u) := by
    rw [hobj, mul_inv_cancel_left₀ hli]
  rw [hi]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (Nat.cast_nonneg _) d)
  exact ((coarseB_spec c (z i) (l i) (fun e _ => hc e)).2 q).2 ⟨u, rfl⟩

end LatticeHC

end
