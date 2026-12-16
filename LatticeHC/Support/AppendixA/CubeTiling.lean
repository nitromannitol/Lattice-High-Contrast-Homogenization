import LatticeHC.Support.AppendixA.CoarseDefs
import LatticeHC.Support.Lattice.Membership
import LatticeHC.Support.AppendixA.FaceWeight
import LatticeHC.Support.Lattice.Subdivision

/-!
# Face weights and tilings of cubes

The face weight of an edge of a cube is the number of unit cells containing it, and every lattice
cube of side `L` is tiled by cubes of side `m` and unit cells (Appendix A, `ss:coarse-def`
and `ss:transfer`).
-/

universe u

open MeasureTheory ProbabilityTheory Filter Topology LatticeProb Matrix
open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- The unit cells of the cube containing the edge `(x, j)` in their closure, coordinatewise: the
coordinate `j` of the cell is `x_j`, and another coordinate `i` of the cell is `x_i` or `x_i - 1`,
within the range of the cube. -/
private def cellChoices (z : Site d) (L : ℕ) (x : Site d) (j i : Fin d) : Finset ℤ :=
  if i = j then {x i} else Finset.Ico (max (z i) (x i - 1)) (min (z i + (L : ℤ)) (x i + 1))

/-- The cells of the cube whose closure contains the edge `(x, j)` of the cube form a product of
the coordinatewise choices. -/
private lemma filter_cubeCells_eq_piFinset (z : Site d) (L : ℕ) (x : Site d) (j : Fin d)
    (hj : z j ≤ x j ∧ x j + 1 ≤ z j + (L : ℤ)) :
    (cubeCells z L).filter (fun y => (x, j) ∈ edgesOf y 1) =
      Fintype.piFinset (cellChoices z L x j) := by
  ext y
  simp only [Finset.mem_filter, cubeCells, Fintype.mem_piFinset, Finset.mem_Ico,
    mem_edgesOf_iff_coord, cellChoices]
  rw [← forall_and]
  refine forall_congr' fun i => ?_
  by_cases hij : i = j
  · subst hij
    simp only [if_true, true_and, Finset.mem_singleton, ne_eq, not_true_eq_false, false_and,
      or_false, Nat.cast_one]
    omega
  · rw [if_neg hij, Finset.mem_Ico]
    simp only [hij, false_and, false_or, ne_eq, not_false_eq_true, true_and, Nat.cast_one]
    omega

/-- The number of choices of the coordinate `i` of a cell whose closure contains an edge
`(x, j)` of the cube: two for a coordinate `i ≠ j` strictly inside the cube, one otherwise. -/
private lemma card_cellChoices (z : Site d) {L : ℕ} (hL : 1 ≤ L) (x : Site d) (j i : Fin d)
    (hx : z i ≤ x i ∧ x i ≤ z i + (L : ℤ)) :
    (cellChoices z L x j i).card =
      if i ≠ j ∧ ¬ (x i = z i ∨ x i = z i + (L : ℤ)) then 2 else 1 := by
  by_cases hij : i = j
  · simp [cellChoices, hij]
  · rw [cellChoices, if_neg hij, Int.card_Ico]
    by_cases hb : x i = z i ∨ x i = z i + (L : ℤ)
    · rw [if_neg (fun h => h.2 hb)]
      omega
    · rw [if_pos ⟨hij, hb⟩]
      omega

/-- The coordinate weight `(1/2)^{[i ≠ j]}` times the number of choices of the coordinate `i` is
the coordinate factor of the face weight. -/
private lemma cellChoices_weight (z : Site d) {L : ℕ} (hL : 1 ≤ L) (x : Site d) (j i : Fin d)
    (hx : z i ≤ x i ∧ x i ≤ z i + (L : ℤ)) :
    (if i = j then (1 : ℝ) else 1 / 2) * ((cellChoices z L x j i).card : ℝ) =
      if i ≠ j ∧ (x i = z i ∨ x i = z i + (L : ℤ)) then (1 / 2 : ℝ) else 1 := by
  rw [card_cellChoices z hL x j i hx]
  by_cases hij : i = j
  · simp [hij]
  · by_cases hb : x i = z i ∨ x i = z i + (L : ℤ)
    · simp [hij, hb]
    · simp only [hij, hb, if_false, ne_eq, not_false_eq_true, true_and, if_true]
      norm_num

/-- `2^{-(d-1)}` is the product over the coordinates of `1` at `j` and `1/2` elsewhere. -/
private lemma half_pow_eq_prod (j : Fin d) :
    (1 / 2 : ℝ) ^ (d - 1) = ∏ i : Fin d, if i = j then (1 : ℝ) else 1 / 2 := by
  classical
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  have h : (Finset.univ.filter fun i : Fin d => ¬ i = j) = Finset.univ.erase j := by
    simpa only [ne_eq] using Finset.filter_ne' (Finset.univ : Finset (Fin d)) j
  rw [h, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]

/-- **The face weight is a cell count**: for an edge `e ⊂ □`, `w_□(e) = 2^{-(d-1)}` times
the number of unit cells of `□` whose closure contains `e` (`e ∈ edgesOf x 1`). Hence face weights
add under every partition of the cells of `□`, not only under regular subdivision
(`sum_weighted_edgesOf_children` of `Subdivision` is the regular case). Route: `k(e)` is the
number of coordinates `i ≠ j` with `e_i` on the boundary, and each such coordinate halves the
`2^{d-1}` cells around the edge. Facts used: `faceWeight_eq_prod_ite` (`Subdivision`);
`mem_edgesOf_iff_coord` (`Membership`); `mem_edgesOf_iff` (`FaceWeight`). -/
theorem faceWeight_eq_cell_count (z : Site d) (L : ℕ) {e : Edge d} (he : e ∈ edgesOf z L) :
    faceWeight z L e = (1 / 2 : ℝ) ^ (d - 1) *
      (((cubeCells z L).filter fun x => e ∈ edgesOf x 1).card : ℝ) := by
  classical
  obtain ⟨x, j⟩ := e
  have hcoord := (mem_edgesOf_iff_coord z L (x, j)).1 he
  simp only at hcoord
  have hrangej : z j ≤ x j ∧ x j + 1 ≤ z j + (L : ℤ) := by
    rcases hcoord j with h | h
    · exact ⟨h.2.1, h.2.2⟩
    · exact absurd rfl h.1
  have hL : 1 ≤ L := by omega
  have hrange : ∀ i, z i ≤ x i ∧ x i ≤ z i + (L : ℤ) := by
    intro i
    rcases hcoord i with h | h
    · omega
    · exact ⟨h.2.1, h.2.2⟩
  rw [filter_cubeCells_eq_piFinset z L x j hrangej, Fintype.card_piFinset, Nat.cast_prod,
    faceWeight_eq_prod_ite, half_pow_eq_prod j, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => (cellChoices_weight z hL x j i (hrange i)).symm

/-- The cells of a cube of side `1` are the single cell at its corner. -/
private lemma mem_cubeCells_one_iff (z x : Site d) : x ∈ cubeCells z 1 ↔ x = z := by
  rw [mem_cubeCells_iff_coord]
  constructor
  · intro h
    funext i
    have := h i
    push_cast at this
    omega
  · rintro rfl i
    simp

/-- The cells of a cube are cells of every larger cube with the same corner. -/
private lemma cubeCells_subset_of_le (z : Site d) {L L' : ℕ} (h : L ≤ L') :
    cubeCells z L ⊆ cubeCells z L' := by
  intro x hx
  rw [mem_cubeCells_iff_coord] at hx ⊢
  intro i
  have h' : (L : ℤ) ≤ L' := by exact_mod_cast h
  have := hx i
  omega

/-- The lower corner `Z + m y` of the tile of side `m` indexed by `y ∈ {0, …, N - 1}^d`. -/
private def tileCorner (Z : Site d) (m N : ℕ) (y : Fin d → Fin N) : Site d :=
  fun i => Z i + (m : ℤ) * ((y i : ℕ) : ℤ)

/-- A site is a cell of the tile `y` exactly when each coordinate lies in the half-open range of
length `m` starting at the corner. -/
private lemma mem_cubeCells_tile_iff (Z : Site d) (m N : ℕ) (y : Fin d → Fin N) (x : Site d) :
    x ∈ cubeCells (tileCorner Z m N y) m ↔
      ∀ i, Z i + (m : ℤ) * ((y i : ℕ) : ℤ) ≤ x i ∧
        x i < Z i + (m : ℤ) * ((y i : ℕ) : ℤ) + (m : ℤ) := by
  rw [mem_cubeCells_iff_coord]
  rfl

/-- The cells of a tile are cells of the cube of side `m N`. -/
private lemma cubeCells_tile_subset (Z : Site d) (m N : ℕ) (y : Fin d → Fin N) :
    cubeCells (tileCorner Z m N y) m ⊆ cubeCells Z (m * N) := by
  intro x hx
  rw [mem_cubeCells_tile_iff] at hx
  rw [mem_cubeCells_iff_coord]
  intro i
  have h1 : ((y i : ℕ) : ℤ) + 1 ≤ N := by exact_mod_cast (y i).isLt
  have h2 : (m : ℤ) * (((y i : ℕ) : ℤ) + 1) ≤ m * N :=
    mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg m)
  have h3 : (0 : ℤ) ≤ m * ((y i : ℕ) : ℤ) := mul_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg _)
  have := hx i
  push_cast
  constructor <;> nlinarith [this.1, this.2]

/-- Every cell of the cube of side `m N` is a cell of some tile. -/
private lemma exists_tile_of_mem (Z : Site d) {m : ℕ} (hm : 1 ≤ m) (N : ℕ) {x : Site d}
    (hx : x ∈ cubeCells Z (m * N)) : ∃ y : Fin d → Fin N, x ∈ cubeCells (tileCorner Z m N y) m := by
  rw [mem_cubeCells_iff_coord] at hx
  have hy : ∀ i, (x i - Z i).toNat / m < N := by
    intro i
    obtain ⟨h1, h2⟩ := hx i
    rw [Nat.div_lt_iff_lt_mul hm, mul_comm]
    push_cast at h2
    omega
  refine ⟨fun i => ⟨(x i - Z i).toNat / m, hy i⟩, ?_⟩
  rw [mem_cubeCells_tile_iff]
  intro i
  obtain ⟨h1, h2⟩ := hx i
  have h3 : m * ((x i - Z i).toNat / m) ≤ (x i - Z i).toNat := Nat.mul_div_le _ _
  have h4 : (x i - Z i).toNat < m * ((x i - Z i).toNat / m + 1) :=
    Nat.lt_mul_div_succ _ (by omega)
  have h3' : (m : ℤ) * (((x i - Z i).toNat / m : ℕ) : ℤ) ≤ ((x i - Z i).toNat : ℤ) := by
    exact_mod_cast h3
  have h4' : ((x i - Z i).toNat : ℤ) < (m : ℤ) * ((((x i - Z i).toNat / m : ℕ) : ℤ) + 1) := by
    exact_mod_cast h4
  have h5 : ((x i - Z i).toNat : ℤ) = x i - Z i := Int.toNat_of_nonneg (by omega)
  simp only
  constructor <;> nlinarith [h3', h4', h5]

/-- Two tiles whose indices have `y i < y' i` in some coordinate `i` have disjoint cells. -/
private lemma disjoint_tiles_of_lt (Z : Site d) (m N : ℕ) (y y' : Fin d → Fin N) (i : Fin d)
    (h : y i < y' i) :
    Disjoint (cubeCells (tileCorner Z m N y) m) (cubeCells (tileCorner Z m N y') m) := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  rw [mem_cubeCells_tile_iff] at hx hx'
  have h1 := (hx i).2
  have h2 := (hx' i).1
  have h3 : ((y i : ℕ) : ℤ) + 1 ≤ ((y' i : ℕ) : ℤ) := by
    have : (y i : ℕ) + 1 ≤ (y' i : ℕ) := h
    exact_mod_cast this
  have h4 : (m : ℤ) * (((y i : ℕ) : ℤ) + 1) ≤ m * ((y' i : ℕ) : ℤ) :=
    mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg m)
  linarith

/-- Distinct tiles have disjoint cells. -/
private lemma disjoint_tiles (Z : Site d) (m N : ℕ) {y y' : Fin d → Fin N} (hne : y ≠ y') :
    Disjoint (cubeCells (tileCorner Z m N y) m) (cubeCells (tileCorner Z m N y') m) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  rcases lt_or_gt_of_ne hi with h | h
  · exact disjoint_tiles_of_lt Z m N y y' i h
  · exact (disjoint_tiles_of_lt Z m N y' y i h).symm

/-- **A tiling of a cube by cubes of two sizes.** For `1 ≤ m ≤ L`, the unit cells of
`Z + {0,…,L}^d` are partitioned into the cells of cubes of side `m` and of side `1`, and at least
`⌊L/m⌋^d` of the cubes have side `m`. Route: index the big cubes by `y ∈ {0,…,⌊L/m⌋-1}^d`
(`Z + m y`, side `m`; `Fintype.piFinset`) and the remaining cells of `cubeCells Z L` by themselves
(`l = 1`); the partition properties are coordinatewise statements on `Finset.Ico`. -/
theorem exists_tiling (Z : Site d) {m L : ℕ} (hm : 1 ≤ m) :
    ∃ (ι : Type) (_ : Fintype ι) (z : ι → Site d) (l : ι → ℕ),
      (∀ i, l i = m ∨ l i = 1) ∧
      (∀ x : Site d, x ∈ cubeCells Z L ↔ ∃ i, x ∈ cubeCells (z i) (l i)) ∧
      (∀ i j, i ≠ j → Disjoint (cubeCells (z i) (l i)) (cubeCells (z j) (l j))) ∧
      (L / m) ^ d ≤ (Finset.univ.filter fun i => l i = m).card := by
  classical
  have hmN : m * (L / m) ≤ L := Nat.mul_div_le L m
  refine ⟨(Fin d → Fin (L / m)) ⊕ {x // x ∈ cubeCells Z L \ cubeCells Z (m * (L / m))},
    inferInstance, Sum.elim (tileCorner Z m (L / m)) (fun r => r.1),
    Sum.elim (fun _ => m) (fun _ => 1), ?_, ?_, ?_, ?_⟩
  · rintro (y | r)
    · exact Or.inl rfl
    · exact Or.inr rfl
  · intro x
    constructor
    · intro hx
      by_cases hx' : x ∈ cubeCells Z (m * (L / m))
      · obtain ⟨y, hy⟩ := exists_tile_of_mem Z hm (L / m) hx'
        exact ⟨Sum.inl y, hy⟩
      · exact ⟨Sum.inr ⟨x, Finset.mem_sdiff.2 ⟨hx, hx'⟩⟩, (mem_cubeCells_one_iff _ _).2 rfl⟩
    · rintro ⟨(y | r), hx⟩
      · exact cubeCells_subset_of_le Z hmN (cubeCells_tile_subset Z m (L / m) y hx)
      · have h := (mem_cubeCells_one_iff _ _).1 hx
        rw [h]
        exact (Finset.mem_sdiff.1 r.2).1
  · rintro (y | r) (y' | r') hne
    · exact disjoint_tiles Z m (L / m) (fun h => hne (congrArg Sum.inl h))
    · rw [Finset.disjoint_left]
      intro x hx hx'
      have h : x = r'.1 := (mem_cubeCells_one_iff _ _).1 hx'
      have h2 := cubeCells_tile_subset Z m (L / m) y hx
      rw [h] at h2
      exact (Finset.mem_sdiff.1 r'.2).2 h2
    · rw [Finset.disjoint_left]
      intro x hx hx'
      have h : x = r.1 := (mem_cubeCells_one_iff _ _).1 hx
      have h2 := cubeCells_tile_subset Z m (L / m) y' hx'
      rw [h] at h2
      exact (Finset.mem_sdiff.1 r.2).2 h2
    · rw [Finset.disjoint_left]
      intro x hx hx'
      have h : x = r.1 := (mem_cubeCells_one_iff _ _).1 hx
      have h' : x = r'.1 := (mem_cubeCells_one_iff _ _).1 hx'
      exact hne (congrArg Sum.inr (Subtype.ext (h.symm.trans h')))
  · calc (L / m) ^ d = (Finset.univ : Finset (Fin d → Fin (L / m))).card := by
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      _ ≤ _ := Finset.card_le_card_of_injOn Sum.inl (fun y _ => by simp)
          Sum.inl_injective.injOn

end LatticeHC

end
