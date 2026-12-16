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
import LatticeHC.Support.AppendixA.PartitionCalculus
import LatticeHC.Support.AppendixA.Sandwich
import LatticeHC.Support.Lattice.Membership

/-!
# Subadditivity of A over a partition into cubes

If the unit cells of a lattice cube are partitioned into the cells of smaller cubes, then `p·A p` is
at most the volume-weighted average of the tiles' `p·A p` (proof of `p:coarse`). The tiles'
Dirichlet minimizers glue to a competitor, and since face weights are cell counts, weighted edge
sums add over the tiles.
-/

open MeasureTheory ProbabilityTheory Filter Topology LatticeProb Matrix
open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- A site of the cube `z + {0, …, L}^d` with a coordinate on the boundary of the cube lies on its
vertex boundary. -/
private lemma mem_vertexBoundary_of_coord_eq (z : Site d) (L : ℕ) {x : Site d}
    (hx : x ∈ latticeCube z L) (k : Fin d) (h : x k = z k ∨ x k = z k + (L : ℤ)) :
    x ∈ vertexBoundary z L := by
  classical
  unfold vertexBoundary
  rw [Finset.mem_filter]
  refine ⟨hx, ?_⟩
  rcases h with h | h
  · refine ⟨x - unit k, Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, by simp⟩, ?_⟩
    rw [mem_latticeCube_iff_coord]
    intro hall
    have h1 := (hall k).1
    simp only [Pi.sub_apply, unit, Pi.single_eq_same] at h1
    omega
  · refine ⟨x + unit k, Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, by simp⟩, ?_⟩
    rw [mem_latticeCube_iff_coord]
    intro hall
    have h1 := (hall k).2
    simp only [Pi.add_apply, unit, Pi.single_eq_same] at h1
    omega

/-- Every site of a cube of positive side lies in the closure of one of its unit cells. -/
private lemma exists_cell_of_mem_latticeCube (z : Site d) {L : ℕ} (hL : 1 ≤ L) {x : Site d}
    (hx : x ∈ latticeCube z L) : ∃ y ∈ cubeCells z L, x ∈ latticeCube y 1 := by
  rw [mem_latticeCube_iff_coord] at hx
  have hL' : (1 : ℤ) ≤ L := by exact_mod_cast hL
  refine ⟨fun k => if x k < z k + L then x k else x k - 1, ?_, ?_⟩
  · rw [mem_cubeCells_iff_coord]
    intro k
    have := hx k
    split_ifs with h <;> omega
  · rw [mem_latticeCube_iff_coord]
    intro k
    have := hx k
    push_cast
    split_ifs with h <;> omega

/-- The closure of a unit cell of a cube lies in the cube. -/
private lemma latticeCube_one_subset_of_mem_cubeCells {z y : Site d} {L : ℕ}
    (hy : y ∈ cubeCells z L) : latticeCube y 1 ⊆ latticeCube z L := by
  intro x hx
  rw [mem_cubeCells_iff_coord] at hy
  rw [mem_latticeCube_iff_coord] at hx ⊢
  intro k
  have h1 := hy k
  have h2 := hx k
  push_cast at h2
  omega

/-- If the cells of a cube of positive side are cells of another cube, the cube lies in the other
cube. -/
private lemma latticeCube_subset_of_cubeCells_subset {z z' : Site d} {L L' : ℕ} (hL' : 1 ≤ L')
    (h : cubeCells z' L' ⊆ cubeCells z L) : latticeCube z' L' ⊆ latticeCube z L := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := exists_cell_of_mem_latticeCube z' hL' hx
  exact latticeCube_one_subset_of_mem_cubeCells (h hy) hxy

/-- A site common to two cubes with disjoint cells lies on the vertex boundary of the first: an
interior site of the first cube has all the cells around it in the first cube, and one of them is
a cell of the second cube. -/
private lemma mem_vertexBoundary_of_mem_latticeCube_inter {z z' : Site d} {L L' : ℕ}
    (hL' : 1 ≤ L') (hdisj : Disjoint (cubeCells z L) (cubeCells z' L')) {x : Site d}
    (hx : x ∈ latticeCube z L) (hx' : x ∈ latticeCube z' L') : x ∈ vertexBoundary z L := by
  by_contra hb
  have hint : ∀ k, z k < x k ∧ x k < z k + (L : ℤ) := by
    intro k
    have h := (mem_latticeCube_iff_coord z x L).1 hx k
    by_cases h1 : x k = z k ∨ x k = z k + (L : ℤ)
    · exact absurd (mem_vertexBoundary_of_coord_eq z L hx k h1) hb
    · omega
  obtain ⟨y, hy, hxy⟩ := exists_cell_of_mem_latticeCube z' hL' hx'
  rw [mem_latticeCube_iff_coord] at hxy
  refine Finset.disjoint_left.1 hdisj ?_ hy
  rw [mem_cubeCells_iff_coord]
  intro k
  have h1 := hint k
  have h2 := hxy k
  push_cast at h2
  omega

/-- **Subadditivity over a partition of the cells** (proof of `p:coarse`, "since face weights
add, the gluing behind the upper bound in `(e:matrix-sandwich)`"): if the cells of `Z + {0,…,L}^d`
are partitioned into the cells of cubes `z_i + {0,…,l_i}^d`, then
`p·A_Z p ≤ L^{-d} Σ_i l_i^d p·A_{z_i} p`. Route: glue the minimizers of the tiles (they agree
with `p·x` on the vertex boundary of every tile, and a vertex of two tiles lies on the boundary of
both), a competitor on `Z` whose energy is `L^{-d} Σ_i l_i^d ℰ_{T_i}(v_i)` by
`faceWeight_eq_cell_count`. From `Sandwich`: `mem_vertexBoundary_of_mem_subcube`; from
`CoarseDefs`: `cubeEnergy_congr`. -/
theorem coarseA_le_partition_average (c : Edge d → ℝ) (hc : ∀ e, 0 < c e) {ι : Type*}
    [Fintype ι] (Z : Site d) {L : ℕ} (hL : 1 ≤ L) (z : ι → Site d) (l : ι → ℕ)
    (hl : ∀ i, 1 ≤ l i)
    (hcov : ∀ x : Site d, x ∈ cubeCells Z L ↔ ∃ i, x ∈ cubeCells (z i) (l i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (cubeCells (z i) (l i)) (cubeCells (z j) (l j)))
    (p : Fin d → ℝ) :
    p ⬝ᵥ (coarseA c Z L (fun e _ => hc e) *ᵥ p) ≤ ((L : ℝ) ^ d)⁻¹ *
      ∑ i, (l i : ℝ) ^ d * (p ⬝ᵥ (coarseA c (z i) (l i) (fun e _ => hc e) *ᵥ p)) := by
  classical
  have hspec := fun i => (coarseA_spec c (z i) (l i) (fun e _ => hc e)).2 p
  choose v hv1 hv2 using fun i => (hspec i).1
  let u : Site d → ℝ := fun x => affine p x +
    ∑ i, if x ∈ latticeCube (z i) (l i) then v i x - affine p x else 0
  have hu_eq : ∀ i, ∀ x ∈ latticeCube (z i) (l i), u x = v i x := by
    intro i x hx
    have h0 : (∑ j, if x ∈ latticeCube (z j) (l j) then v j x - affine p x else 0) =
        v i x - affine p x := by
      rw [Finset.sum_eq_single i, if_pos hx]
      · intro j _ hji
        by_cases hxj : x ∈ latticeCube (z j) (l j)
        · rw [if_pos hxj, hv1 j x (mem_vertexBoundary_of_mem_latticeCube_inter (hl i)
            (hdisj j i hji) hxj hx), sub_self]
        · rw [if_neg hxj]
      · intro h
        exact absurd (Finset.mem_univ i) h
    show affine p x + _ = _
    rw [h0]
    ring
  have hu_bdry : ∀ x ∈ vertexBoundary Z L, u x = affine p x := by
    intro x hx
    have hxZ : x ∈ latticeCube Z L := (Finset.mem_filter.1 hx).1
    obtain ⟨y, hy, hxy⟩ := exists_cell_of_mem_latticeCube Z hL hxZ
    obtain ⟨i, hi⟩ := (hcov y).1 hy
    have hxi : x ∈ latticeCube (z i) (l i) := latticeCube_one_subset_of_mem_cubeCells hi hxy
    have hsub : latticeCube (z i) (l i) ⊆ latticeCube Z L :=
      latticeCube_subset_of_cubeCells_subset (hl i) fun y hy => (hcov y).2 ⟨i, hy⟩
    rw [hu_eq i x hxi]
    exact hv1 i x (mem_vertexBoundary_of_mem_subcube hsub hxi hx)
  have hZ := ((coarseA_spec c Z L (fun e _ => hc e)).2 p).2 ⟨u, hu_bdry, rfl⟩
  have hsum := sum_weighted_edgesOf_partition Z z l hcov hdisj
    (fun e => c e * (u e.tgt - u e.src) ^ 2)
  have hl0 : ∀ i, (l i : ℝ) ^ d ≠ 0 := fun i =>
    pow_ne_zero _ (Nat.cast_ne_zero.2 (by have := hl i; omega))
  have hEi : ∀ i, (l i : ℝ) ^ d * cubeEnergy c (z i) (l i) (v i) =
      ∑ e ∈ edgesOf (z i) (l i),
        faceWeight (z i) (l i) e * (c e * (u e.tgt - u e.src) ^ 2) := by
    intro i
    rw [cubeEnergy_congr fun x hx => (hu_eq i x hx).symm]
    unfold cubeEnergy
    rw [← mul_assoc, mul_inv_cancel₀ (hl0 i), one_mul]
    simp only [mul_assoc]
  have hE : cubeEnergy c Z L u = ((L : ℝ) ^ d)⁻¹ *
      ∑ i, (l i : ℝ) ^ d * cubeEnergy c (z i) (l i) (v i) := by
    have h : cubeEnergy c Z L u = ((L : ℝ) ^ d)⁻¹ *
        ∑ e ∈ edgesOf Z L, faceWeight Z L e * (c e * (u e.tgt - u e.src) ^ 2) := by
      unfold cubeEnergy
      simp only [mul_assoc]
    rw [h, hsum]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => (hEi i).symm)
  rw [hE] at hZ
  refine hZ.trans (le_of_eq (congrArg _ (Finset.sum_congr rfl fun i _ => ?_)))
  rw [hv2 i]

end LatticeHC

end
