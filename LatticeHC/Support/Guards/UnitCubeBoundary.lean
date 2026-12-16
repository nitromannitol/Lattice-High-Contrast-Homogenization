import LatticeHC.Support.Lattice.Membership

/-!
# Every vertex of a cube of side one is a boundary vertex

The vertex boundary of the lattice cube `□ = z + {0, …, L}^d` consists of the vertices of `□` having
a lattice neighbour outside `□`. For `L = 1` every coordinate of a vertex `x ∈ □` is either `z_i`
or `z_i + 1`, so in the first direction one of the two neighbours `x ± e_0` leaves the cube. Hence
the vertex boundary of a cube of side one is the whole cube.
* If `x_0 = z_0`, the neighbour `x - e_0` has first coordinate `z_0 - 1 < z_0`.
* Otherwise `x_0 = z_0 + 1`, and the neighbour `x + e_0` has first coordinate `z_0 + 2 > z_0 + 1`.

The hypothesis `0 < d` is necessary: with no coordinates the cube is a single point, which has no
neighbour outside it.
-/

namespace LatticeHC

open LatticeProb

variable {d : ℕ}

noncomputable section

/-- The site `x + e_i` is a neighbour of `x`. -/
private lemma add_unit_mem_nbrFinset (x : Site d) (i : Fin d) : x + unit i ∈ nbrFinset x := by
  simp only [nbrFinset, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  exact ⟨i, Or.inl rfl⟩

/-- The site `x - e_i` is a neighbour of `x`. -/
private lemma sub_unit_mem_nbrFinset (x : Site d) (i : Fin d) : x - unit i ∈ nbrFinset x := by
  simp only [nbrFinset, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  exact ⟨i, Or.inr rfl⟩

/-- The coordinate `i` of `x - e_i` is `x_i - 1`. -/
private lemma sub_unit_apply_self (x : Site d) (i : Fin d) : (x - unit i) i = x i - 1 := by
  simp [unit]

/-- The coordinate `i` of `x + e_i` is `x_i + 1`. -/
private lemma add_unit_apply_self (x : Site d) (i : Fin d) : (x + unit i) i = x i + 1 := by
  rw [add_unit_apply_coord, if_pos rfl]

/-- On a cube of side one every vertex is a boundary vertex: the vertex boundary of the cube
`z + {0, 1}^d` is the whole cube. The hypothesis `0 < d` is necessary, as for `d = 0` the cube is a
single point with no neighbour outside it. -/
theorem vertexBoundary_one (hd : 0 < d) (z : Site d) :
    vertexBoundary z 1 = latticeCube z 1 := by
  apply Finset.Subset.antisymm
  · exact Finset.filter_subset _ _
  · intro x hx
    rw [vertexBoundary, Finset.mem_filter]
    refine ⟨hx, ?_⟩
    have hcoord := (mem_latticeCube_iff_coord z x 1).1 hx
    obtain ⟨h1, h2⟩ := hcoord ⟨0, hd⟩
    by_cases hxz : x ⟨0, hd⟩ = z ⟨0, hd⟩
    · refine ⟨x - unit ⟨0, hd⟩, sub_unit_mem_nbrFinset x ⟨0, hd⟩, fun hy => ?_⟩
      have hy' := ((mem_latticeCube_iff_coord z (x - unit ⟨0, hd⟩) 1).1 hy ⟨0, hd⟩).1
      rw [sub_unit_apply_self] at hy'
      omega
    · refine ⟨x + unit ⟨0, hd⟩, add_unit_mem_nbrFinset x ⟨0, hd⟩, fun hy => ?_⟩
      have hy' := ((mem_latticeCube_iff_coord z (x + unit ⟨0, hd⟩) 1).1 hy ⟨0, hd⟩).2
      rw [add_unit_apply_self] at hy'
      omega

/-- Every vertex of a cube of side one lies in its vertex boundary. -/
theorem mem_vertexBoundary_one (hd : 0 < d) (z x : Site d) (hx : x ∈ latticeCube z 1) :
    x ∈ vertexBoundary z 1 := by
  rw [vertexBoundary_one hd z]
  exact hx

end

end LatticeHC
