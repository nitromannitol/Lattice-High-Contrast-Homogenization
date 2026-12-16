import LatticeHC.Support.AppendixA.CubeTiling
import LatticeHC.Support.Lattice.Membership

/-!
# Cell calculus for partitions of a cube into tiles

If the unit cells of a lattice cube `Z + {0, …, L}^d` are partitioned into the cells of finitely
many cubes `z_i + {0, …, l_i}^d` (a family covering the cells with pairwise disjoint cells), then
face weights, being cell counts, add over the tiles, and so do face-weighted sums of any edge
function over the edge sets. This module states these facts once, for the subadditivity of both
sides `A` and `B` of the coarse-grained matrices (proof of `p:coarse`). No positivity of the tile
sides is assumed.
-/

open LatticeProb

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- The edges of a unit cell of a cube are edges of the cube. -/
lemma edgesOf_one_subset_of_mem_cubeCells (Z : Site d) {L : ℕ} {x : Site d}
    (hx : x ∈ cubeCells Z L) : edgesOf x 1 ⊆ edgesOf Z L := by
  intro e he
  simp only [edgesOf, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
    mem_latticeCube_iff_coord] at he ⊢
  rw [mem_cubeCells_iff_coord] at hx
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have h1 := hx i
    have h2 := he.1 i
    push_cast at h2
    omega
  · have h1 := hx i
    have h2 := he.2 i
    push_cast at h2
    omega

/-- The face weight, cut off to zero off the edges of the cube, is `2^{-(d-1)}` times the number of
unit cells of the cube whose closure contains the edge. -/
lemma indicator_faceWeight_eq_cell_count (z : Site d) (L : ℕ) (e : Edge d) :
    (open Classical in if e ∈ edgesOf z L then faceWeight z L e else 0) =
      (1 / 2 : ℝ) ^ (d - 1) *
        (((cubeCells z L).filter fun x => e ∈ edgesOf x 1).card : ℝ) := by
  classical
  by_cases he : e ∈ edgesOf z L
  · rw [if_pos he]
    exact faceWeight_eq_cell_count z L he
  · rw [if_neg he]
    have : (cubeCells z L).filter (fun x => e ∈ edgesOf x 1) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun x hx hex => he ?_
      exact edgesOf_one_subset_of_mem_cubeCells z hx hex
    rw [this]
    simp

/-- Cell counts add over a partition of the cells. -/
lemma card_filter_cubeCells_eq_sum {ι : Type*} [Fintype ι] (Z : Site d) {L : ℕ}
    (z : ι → Site d) (l : ι → ℕ)
    (hcov : ∀ x : Site d, x ∈ cubeCells Z L ↔ ∃ i, x ∈ cubeCells (z i) (l i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (cubeCells (z i) (l i)) (cubeCells (z j) (l j)))
    (P : Site d → Prop) [DecidablePred P] :
    ((cubeCells Z L).filter P).card = ∑ i, ((cubeCells (z i) (l i)).filter P).card := by
  classical
  have h : (cubeCells Z L).filter P =
      Finset.univ.biUnion fun i => (cubeCells (z i) (l i)).filter P := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, hcov x]
    constructor
    · rintro ⟨⟨i, hi⟩, hP⟩
      exact ⟨i, hi, hP⟩
    · rintro ⟨i, hi, hP⟩
      exact ⟨⟨i, hi⟩, hP⟩
  rw [h, Finset.card_biUnion]
  intro i _ j _ hij
  exact (hdisj i j hij).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

/-- Face weights add over a partition of the unit cells of a cube into the cells of subcubes. -/
lemma indicator_faceWeight_eq_sum_tiles {ι : Type*} [Fintype ι] (Z : Site d) {L : ℕ}
    (z : ι → Site d) (l : ι → ℕ)
    (hcov : ∀ x : Site d, x ∈ cubeCells Z L ↔ ∃ i, x ∈ cubeCells (z i) (l i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (cubeCells (z i) (l i)) (cubeCells (z j) (l j)))
    (e : Edge d) :
    (open Classical in if e ∈ edgesOf Z L then faceWeight Z L e else 0) =
      ∑ i, (open Classical in
        if e ∈ edgesOf (z i) (l i) then faceWeight (z i) (l i) e else 0) := by
  classical
  simp only [indicator_faceWeight_eq_cell_count]
  rw [← Finset.mul_sum, ← Nat.cast_sum]
  congr 2
  exact card_filter_cubeCells_eq_sum Z z l hcov hdisj fun x => e ∈ edgesOf x 1

/-- The edges of a subcube whose cells are cells of the cube are edges of the cube. -/
lemma edgesOf_subset_of_cells_subset {ι : Type*} [Fintype ι] (Z : Site d) {L : ℕ}
    (z : ι → Site d) (l : ι → ℕ)
    (hcov : ∀ x : Site d, x ∈ cubeCells Z L ↔ ∃ i, x ∈ cubeCells (z i) (l i)) (i : ι) :
    edgesOf (z i) (l i) ⊆ edgesOf Z L := by
  classical
  intro e he
  have hpos : 0 < faceWeight (z i) (l i) e := by
    unfold faceWeight
    positivity
  have h := indicator_faceWeight_eq_cell_count (z i) (l i) e
  rw [if_pos he] at h
  have hne : ((cubeCells (z i) (l i)).filter fun x => e ∈ edgesOf x 1).Nonempty := by
    rw [← Finset.card_pos]
    by_contra hcard
    have h0 : (((cubeCells (z i) (l i)).filter fun x => e ∈ edgesOf x 1).card : ℝ) = 0 := by
      have : ((cubeCells (z i) (l i)).filter fun x => e ∈ edgesOf x 1).card = 0 :=
        Nat.eq_zero_of_not_pos hcard
      simp [this]
    rw [h0, mul_zero] at h
    linarith
  obtain ⟨x, hx⟩ := hne
  rw [Finset.mem_filter] at hx
  exact edgesOf_one_subset_of_mem_cubeCells Z ((hcov x).2 ⟨i, hx.1⟩) hx.2

/-- **Weights add over tiles**: the face-weighted sum of any edge function over the edges of the
cube is the sum over the tiles of the face-weighted sums over the edges of each tile. -/
lemma sum_weighted_edgesOf_partition {ι : Type*} [Fintype ι] (Z : Site d) {L : ℕ}
    (z : ι → Site d) (l : ι → ℕ)
    (hcov : ∀ x : Site d, x ∈ cubeCells Z L ↔ ∃ i, x ∈ cubeCells (z i) (l i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (cubeCells (z i) (l i)) (cubeCells (z j) (l j)))
    (g : Edge d → ℝ) :
    ∑ e ∈ edgesOf Z L, faceWeight Z L e * g e =
      ∑ i, ∑ e ∈ edgesOf (z i) (l i), faceWeight (z i) (l i) e * g e := by
  classical
  have hi : ∀ i, ∑ e ∈ edgesOf (z i) (l i), faceWeight (z i) (l i) e * g e =
      ∑ e ∈ edgesOf Z L,
        (if e ∈ edgesOf (z i) (l i) then faceWeight (z i) (l i) e else 0) * g e := by
    intro i
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 (edgesOf_subset_of_cells_subset Z z l hcov i)]
  simp only [hi]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [← Finset.sum_mul, ← indicator_faceWeight_eq_sum_tiles Z z l hcov hdisj e, if_pos he]

end LatticeHC

end
