import LatticeHC.Support.Lattice.Membership

/-!
# Face weight one at the edges of a non-boundary vertex

For a lattice cube `□ = z + {0, …, L}^d` with `L ≥ 1`, a vertex `x ∈ □` lies in the vertex boundary
of `□` exactly when one of its coordinates is extremal, `x_i = z_i` or `x_i = z_i + L`. The vertices
of `□` outside the vertex boundary are therefore the ones with every coordinate strictly interior.

An edge `e ⊂ □` has face count `k(e) = #{i ≠ j(e) : e.src_i ∈ {z_i, z_i + L}}`. If one endpoint of
`e` is not a boundary vertex, then every coordinate of that endpoint is strictly interior, and the
coordinates of the other endpoint differ from it only in the direction `j(e)`, which `k(e)` does not
test. So `k(e) = 0` and the face weight `2^{-k(e)}` is `1`. This is why the Euler–Lagrange equation
of the face-weighted energy at a vertex that is not a boundary vertex is the plain lattice
Laplacian.
-/

namespace LatticeHC

open LatticeProb

variable {d : ℕ}

noncomputable section

/-- The coordinate `i` of `x - e_j` is `x_i - 1` if `i = j` and `x_i` otherwise. -/
private lemma sub_unit_apply_coord (x : Site d) (j i : Fin d) :
    (x - unit j) i = x i - if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst h; simp [unit]
  · simp [unit, h]

/-- A vertex of the cube is a boundary vertex exactly when some coordinate is extremal. The
hypothesis `0 < L` is not needed for this equivalence (for `L = 0` both sides hold); it is kept so
that the statement has the same shape as the rest of this module. -/
theorem mem_vertexBoundary_iff_coord (z x : Site d) (L : ℕ) (_hL : 0 < L)
    (hx : x ∈ latticeCube z L) :
    x ∈ vertexBoundary z L ↔ ∃ i, x i = z i ∨ x i = z i + (L : ℤ) := by
  classical
  simp only [vertexBoundary, Finset.mem_filter, hx, true_and]
  constructor
  · rintro ⟨y, hy, hyc⟩
    rw [nbrFinset, Finset.mem_biUnion] at hy
    obtain ⟨i, -, hi⟩ := hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [mem_latticeCube_iff_coord] at hx hyc
    refine ⟨i, ?_⟩
    have hxi := hx i
    rcases hi with rfl | rfl
    · by_contra hcon
      apply hyc
      intro k
      have hxk := hx k
      rw [add_unit_apply_coord]
      by_cases hk : k = i
      · subst hk
        simp only [if_true]
        omega
      · simp only [hk, if_false]
        omega
    · by_contra hcon
      apply hyc
      intro k
      have hxk := hx k
      rw [sub_unit_apply_coord]
      by_cases hk : k = i
      · subst hk
        simp only [if_true]
        omega
      · simp only [hk, if_false]
        omega
  · rintro ⟨i, hi | hi⟩
    · refine ⟨x - unit i, ?_, ?_⟩
      · rw [nbrFinset, Finset.mem_biUnion]
        exact ⟨i, Finset.mem_univ i, by simp⟩
      · rw [mem_latticeCube_iff_coord]
        intro hall
        have h1 := hall i
        rw [sub_unit_apply_coord] at h1
        simp only [if_true] at h1
        omega
    · refine ⟨x + unit i, ?_, ?_⟩
      · rw [nbrFinset, Finset.mem_biUnion]
        exact ⟨i, Finset.mem_univ i, by simp⟩
      · rw [mem_latticeCube_iff_coord]
        intro hall
        have h1 := hall i
        rw [add_unit_apply_coord] at h1
        simp only [if_true] at h1
        omega

/-- Every coordinate of a vertex of the cube that is not a boundary vertex is strictly interior. -/
theorem coord_lt_of_not_mem_vertexBoundary {z x : Site d} {L : ℕ} (hL : 0 < L)
    (hx : x ∈ latticeCube z L) (hxb : x ∉ vertexBoundary z L) (i : Fin d) :
    z i < x i ∧ x i < z i + (L : ℤ) := by
  rw [mem_vertexBoundary_iff_coord z x L hL hx] at hxb
  rw [mem_latticeCube_iff_coord] at hx
  have hxi := hx i
  have hne : ¬(x i = z i ∨ x i = z i + (L : ℤ)) := fun h => hxb ⟨i, h⟩
  omega

/-- An edge of the cube incident to a vertex that is not a boundary vertex has face weight one. -/
theorem faceWeight_eq_one_of_src_not_mem_vertexBoundary {z : Site d} {L : ℕ} {e : Edge d}
    (hL : 0 < L) (he : e ∈ edgesOf z L) (hxb : e.src ∉ vertexBoundary z L) :
    faceWeight z L e = 1 := by
  have hsrc : e.src ∈ latticeCube z L := by
    simp only [edgesOf, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at he
    exact he.1
  have hcount : faceCount z L e = 0 := by
    rw [faceCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ hi
    have h := coord_lt_of_not_mem_vertexBoundary hL hsrc hxb i
    have h1 : e.1 i = e.src i := rfl
    omega
  rw [faceWeight, hcount, pow_zero]

/-- Likewise for the target endpoint. -/
theorem faceWeight_eq_one_of_tgt_not_mem_vertexBoundary {z : Site d} {L : ℕ} {e : Edge d}
    (hL : 0 < L) (he : e ∈ edgesOf z L) (hxb : e.tgt ∉ vertexBoundary z L) :
    faceWeight z L e = 1 := by
  have htgt : e.tgt ∈ latticeCube z L := by
    simp only [edgesOf, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at he
    exact he.2
  have hcount : faceCount z L e = 0 := by
    rw [faceCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ hi
    have h := coord_lt_of_not_mem_vertexBoundary hL htgt hxb i
    have h1 : e.tgt i = e.1 i := by
      rw [Edge.tgt, add_unit_apply_coord]
      simp only [hi.1, if_false, add_zero]
    omega
  rw [faceWeight, hcount, pow_zero]

end

end LatticeHC
