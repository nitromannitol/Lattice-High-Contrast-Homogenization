import LatticeHC.Support.AppendixA.CoarseDefs
import LatticeHC.Support.Lattice.Membership
import LatticeHC.Support.AppendixA.FaceWeight
import LatticeHC.Support.AppendixA.Sandwich

/-!
# The coarse-grained matrices under coordinate permutations

Permuting the coordinates of the lattice conjugates the quadratic forms of `A_□` and `B_□` by the
permutation (the point symmetry used for the scalar means in `p:finite-range` (i)).
-/

universe u

open MeasureTheory ProbabilityTheory Filter Topology LatticeProb Matrix
open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- Permuting the coordinates by `σ⁻¹` undoes permuting them by `σ`. -/
private lemma permuteSite_symm_permuteSite (σ : Equiv.Perm (Fin d)) (x : Site d) :
    permuteSite σ.symm (permuteSite σ x) = x := by
  funext i
  simp only [permuteSite, Equiv.symm_symm, Equiv.symm_apply_apply]

/-- Permuting the coordinates by `σ` undoes permuting them by `σ⁻¹`. -/
private lemma permuteSite_permuteSite_symm (σ : Equiv.Perm (Fin d)) (x : Site d) :
    permuteSite σ (permuteSite σ.symm x) = x := by
  funext i
  simp only [permuteSite, Equiv.symm_symm, Equiv.apply_symm_apply]

/-- A coordinate permutation acts additively on sites. -/
private lemma permuteSite_add_apply (σ : Equiv.Perm (Fin d)) (x y : Site d) :
    permuteSite σ (x + y) = permuteSite σ x + permuteSite σ y := by
  funext i
  simp only [permuteSite, Pi.add_apply]

/-- A coordinate permutation respects subtraction of sites. -/
private lemma permuteSite_sub_apply (σ : Equiv.Perm (Fin d)) (x y : Site d) :
    permuteSite σ (x - y) = permuteSite σ x - permuteSite σ y := by
  funext i
  simp only [permuteSite, Pi.sub_apply]

/-- A coordinate permutation sends the unit vector `e_j` to `e_{σ j}`. -/
private lemma permuteSite_unit_apply (σ : Equiv.Perm (Fin d)) (j : Fin d) :
    permuteSite σ (unit j) = unit (σ j) := by
  funext i
  show (Pi.single j (1 : ℤ) : Site d) (σ.symm i) = (Pi.single (σ j) (1 : ℤ) : Site d) i
  rw [Pi.single_apply, Pi.single_apply]
  by_cases h : i = σ j
  · rw [if_pos ((Equiv.symm_apply_eq σ).2 h), if_pos h]
  · rw [if_neg (fun hh => h ((Equiv.symm_apply_eq σ).1 hh)), if_neg h]

/-- The cube `{0, …, L}^d` is invariant under the coordinate permutations. -/
private lemma permuteSite_mem_latticeCube (σ : Equiv.Perm (Fin d)) (x : Site d) (L : ℕ) :
    permuteSite σ x ∈ latticeCube 0 L ↔ x ∈ latticeCube 0 L := by
  simp only [mem_latticeCube_iff_coord, Pi.zero_apply, zero_add]
  exact (σ.forall_congr_left (p := fun k => 0 ≤ x k ∧ x k ≤ (L : ℤ))).symm

/-- The vertex boundary of `{0, …, L}^d`: the sites of the cube with a neighbour `x ± e_j` outside
it. -/
private lemma mem_vertexBoundary_zero_iff (x : Site d) (L : ℕ) :
    x ∈ vertexBoundary 0 L ↔ x ∈ latticeCube 0 L ∧
      ∃ j : Fin d, x + unit j ∉ latticeCube 0 L ∨ x - unit j ∉ latticeCube 0 L := by
  classical
  simp only [vertexBoundary, nbrFinset, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ,
    true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hx, y, ⟨j, rfl | rfl⟩, hy⟩
    · exact ⟨hx, j, Or.inl hy⟩
    · exact ⟨hx, j, Or.inr hy⟩
  · rintro ⟨hx, j, hj | hj⟩
    · exact ⟨hx, x + unit j, ⟨j, Or.inl rfl⟩, hj⟩
    · exact ⟨hx, x - unit j, ⟨j, Or.inr rfl⟩, hj⟩

/-- The vertex boundary of `{0, …, L}^d` is invariant under the coordinate permutations. -/
private lemma permuteSite_mem_vertexBoundary (σ : Equiv.Perm (Fin d)) (x : Site d) (L : ℕ) :
    permuteSite σ x ∈ vertexBoundary 0 L ↔ x ∈ vertexBoundary 0 L := by
  rw [mem_vertexBoundary_zero_iff, mem_vertexBoundary_zero_iff, permuteSite_mem_latticeCube]
  refine and_congr_right fun _ => ?_
  have e1 : ∀ j, permuteSite σ x + unit (σ j) = permuteSite σ (x + unit j) := fun j => by
    rw [permuteSite_add_apply, permuteSite_unit_apply]
  have e2 : ∀ j, permuteSite σ x - unit (σ j) = permuteSite σ (x - unit j) := fun j => by
    rw [permuteSite_sub_apply, permuteSite_unit_apply]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨σ.symm k, ?_⟩
    have h1 := e1 (σ.symm k)
    have h2 := e2 (σ.symm k)
    rw [Equiv.apply_symm_apply] at h1 h2
    rwa [h1, h2, permuteSite_mem_latticeCube, permuteSite_mem_latticeCube] at hk
  · rintro ⟨j, hj⟩
    refine ⟨σ j, ?_⟩
    rwa [e1, e2, permuteSite_mem_latticeCube, permuteSite_mem_latticeCube]

/-- The far endpoint of the permuted edge is the permuted far endpoint. -/
private lemma tgt_permuteEdge (σ : Equiv.Perm (Fin d)) (e : Edge d) :
    (permuteEdge σ e).tgt = permuteSite σ e.tgt := by
  simp only [Edge.tgt, permuteEdge, permuteSite_add_apply, permuteSite_unit_apply]

/-- The permuted edges of the cube `{0, …, L}^d` are exactly its edges. -/
private lemma permuteEdge_mem_edgesOf (σ : Equiv.Perm (Fin d)) (e : Edge d) (L : ℕ) :
    permuteEdge σ e ∈ edgesOf 0 L ↔ e ∈ edgesOf 0 L := by
  rw [mem_edgesOf_iff_endpoints_mem, mem_edgesOf_iff_endpoints_mem, tgt_permuteEdge]
  exact and_congr (permuteSite_mem_latticeCube σ e.1 L) (permuteSite_mem_latticeCube σ e.tgt L)

/-- Permuting the coordinates by `σ⁻¹` undoes permuting the edges by `σ`. -/
private lemma permuteEdge_symm_permuteEdge (σ : Equiv.Perm (Fin d)) (e : Edge d) :
    permuteEdge σ.symm (permuteEdge σ e) = e := by
  simp only [permuteEdge, permuteSite_symm_permuteSite, Equiv.symm_apply_apply]

/-- The face weight of an edge of `{0, …, L}^d` is invariant under the coordinate permutations. -/
private lemma faceWeight_permuteEdge (σ : Equiv.Perm (Fin d)) (L : ℕ) (e : Edge d) :
    faceWeight 0 L (permuteEdge σ e) = faceWeight 0 L e := by
  have key : faceCount 0 L (permuteEdge σ e) = faceCount 0 L e := by
    unfold faceCount
    symm
    refine Finset.card_equiv σ fun k => ?_
    simp [permuteEdge, permuteSite]
  unfold faceWeight
  rw [key]

/-- Un-permuting the far endpoint of a permuted edge gives the far endpoint of the edge. -/
private lemma permute_tgt_permuteEdge (σ : Equiv.Perm (Fin d)) (e : Edge d) :
    permuteSite σ.symm (permuteEdge σ e).tgt = e.tgt := by
  rw [tgt_permuteEdge, permuteSite_symm_permuteSite]

/-- The affine function `p · x` evaluated at a permuted site. -/
private lemma affine_permuteSite (τ : Equiv.Perm (Fin d)) (p : Fin d → ℝ) (x : Site d) :
    affine p (permuteSite τ x) = affine (fun i => p (τ i)) x := by
  unfold affine permuteSite
  calc ∑ i, p i * ((x (τ.symm i) : ℤ) : ℝ)
      = ∑ k, p (τ k) * ((x (τ.symm (τ k)) : ℤ) : ℝ) :=
        (Equiv.sum_comp τ (fun i => p i * ((x (τ.symm i) : ℤ) : ℝ))).symm
    _ = ∑ k, p (τ k) * ((x k : ℤ) : ℝ) := by simp only [Equiv.symm_apply_apply]

/-- The energy of the field `c ∘ permuteEdge σ` is the energy of `c` on the permuted competitor
`u ∘ permuteSite σ⁻¹`. -/
private lemma cubeEnergy_permuteEdge (σ : Equiv.Perm (Fin d)) (c : Edge d → ℝ) (L : ℕ)
    (u : Site d → ℝ) :
    cubeEnergy (fun e => c (permuteEdge σ e)) 0 L u =
      cubeEnergy c 0 L (fun y => u (permuteSite σ.symm y)) := by
  unfold cubeEnergy
  congr 1
  refine Finset.sum_nbij' (permuteEdge σ) (permuteEdge σ.symm) ?_ ?_ ?_ ?_ ?_
  · intro e he
    exact (permuteEdge_mem_edgesOf σ e L).2 he
  · intro e he
    exact (permuteEdge_mem_edgesOf σ.symm e L).2 he
  · intro e _
    exact permuteEdge_symm_permuteEdge σ e
  · intro e _
    simpa only [Equiv.symm_symm] using permuteEdge_symm_permuteEdge σ.symm e
  · intro e _
    have h1 := permute_tgt_permuteEdge σ e
    have h2 : permuteSite σ.symm (permuteEdge σ e).src = e.src := by
      show permuteSite σ.symm (permuteSite σ e.1) = e.1
      exact permuteSite_symm_permuteSite σ e.1
    simp only [h1, h2, faceWeight_permuteEdge]

/-- The pairing of `q` with the mean gradient of `u` is the pairing of `q ∘ σ⁻¹` with the mean
gradient of the permuted competitor `u ∘ permuteSite σ⁻¹`. -/
private lemma dotProduct_cubeMeanGrad_permute (σ : Equiv.Perm (Fin d)) (L : ℕ) (q : Fin d → ℝ)
    (u : Site d → ℝ) :
    (fun i => q (σ.symm i)) ⬝ᵥ cubeMeanGrad 0 L (fun y => u (permuteSite σ.symm y)) =
      q ⬝ᵥ cubeMeanGrad 0 L u := by
  have h : ∀ j, cubeMeanGrad 0 L (fun y => u (permuteSite σ.symm y)) (σ j) =
      cubeMeanGrad 0 L u j := by
    intro j
    unfold cubeMeanGrad
    congr 1
    refine Finset.sum_nbij' (permuteEdge σ.symm) (permuteEdge σ) ?_ ?_ ?_ ?_ ?_
    · intro e he
      rw [Finset.mem_filter] at he ⊢
      refine ⟨(permuteEdge_mem_edgesOf σ.symm e L).2 he.1, ?_⟩
      show σ.symm e.2 = j
      rw [he.2]
      exact Equiv.symm_apply_apply σ j
    · intro e he
      rw [Finset.mem_filter] at he ⊢
      refine ⟨(permuteEdge_mem_edgesOf σ e L).2 he.1, ?_⟩
      show σ e.2 = σ j
      rw [he.2]
    · intro e _
      simpa only [Equiv.symm_symm] using permuteEdge_symm_permuteEdge σ.symm e
    · intro e _
      exact permuteEdge_symm_permuteEdge σ e
    · intro e _
      have h2 : (permuteEdge σ.symm e).src = permuteSite σ.symm e.src := rfl
      simp only [tgt_permuteEdge, h2, faceWeight_permuteEdge]
  unfold dotProduct
  calc ∑ i, q (σ.symm i) * cubeMeanGrad 0 L (fun y => u (permuteSite σ.symm y)) i
      = ∑ j, q (σ.symm (σ j)) * cubeMeanGrad 0 L (fun y => u (permuteSite σ.symm y)) (σ j) :=
        (Equiv.sum_comp σ (fun i => q (σ.symm i) *
          cubeMeanGrad 0 L (fun y => u (permuteSite σ.symm y)) i)).symm
    _ = ∑ j, q j * cubeMeanGrad 0 L u j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [h j, Equiv.symm_apply_apply]

/-- **Covariance of `A_□` under a coordinate permutation** (`□ = {0,…,L}^d`; proof of
`p:finite-range` (i), "by the symmetries"). `σ` maps the cube, its vertex boundary and its face
weights to themselves, the edge `e` to `permuteEdge σ e` and `affine p` to `affine (p ∘ σ⁻¹)`; so
the competitors for `c ∘ permuteEdge σ` correspond to those for `c` (`u ↦ u ∘ permuteSite σ⁻¹`).
Route: compare the `IsLeast` sets of `coarseA_spec` for the two fields (as in `coarseA_congr`). -/
theorem coarseA_form_permute (σ : Equiv.Perm (Fin d)) (c : Edge d → ℝ) (hc : ∀ e, 0 < c e)
    (L : ℕ) (p : Fin d → ℝ) :
    p ⬝ᵥ (coarseA (fun e => c (permuteEdge σ e)) 0 L (fun _ _ => hc _) *ᵥ p) =
      (fun i => p (σ.symm i)) ⬝ᵥ (coarseA c 0 L (fun e _ => hc e) *ᵥ fun i => p (σ.symm i)) := by
  have h1 := (coarseA_spec (fun e => c (permuteEdge σ e)) 0 L (fun _ _ => hc _)).2 p
  have h2 := (coarseA_spec c 0 L (fun e _ => hc e)).2 (fun i => p (σ.symm i))
  have hset : {E | ∃ u : Site d → ℝ, (∀ x ∈ vertexBoundary 0 L, u x = affine p x) ∧
        E = cubeEnergy (fun e => c (permuteEdge σ e)) 0 L u} =
      {E | ∃ u : Site d → ℝ,
        (∀ x ∈ vertexBoundary 0 L, u x = affine (fun i => p (σ.symm i)) x) ∧
        E = cubeEnergy c 0 L u} := by
    ext E
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨fun y => u (permuteSite σ.symm y), fun x hx => ?_, cubeEnergy_permuteEdge σ c L u⟩
      show u (permuteSite σ.symm x) = _
      rw [hu _ ((permuteSite_mem_vertexBoundary σ.symm x L).2 hx), affine_permuteSite]
    · rintro ⟨v, hv, rfl⟩
      refine ⟨fun y => v (permuteSite σ y), fun x hx => ?_, ?_⟩
      · show v (permuteSite σ x) = _
        rw [hv _ ((permuteSite_mem_vertexBoundary σ x L).2 hx), affine_permuteSite]
        simp only [Equiv.symm_apply_apply]
      · rw [cubeEnergy_permuteEdge]
        simp only [permuteSite_permuteSite_symm]
  rw [hset] at h1
  exact h1.unique h2

/-- **Covariance of `B_□` under a coordinate permutation**: same route with the `IsGreatest`
set of `coarseB_spec` (`cubeMeanGrad` permutes its components). -/
theorem coarseB_form_permute (σ : Equiv.Perm (Fin d)) (c : Edge d → ℝ) (hc : ∀ e, 0 < c e)
    (L : ℕ) (q : Fin d → ℝ) :
    q ⬝ᵥ (coarseB (fun e => c (permuteEdge σ e)) 0 L (fun _ _ => hc _) *ᵥ q) =
      (fun i => q (σ.symm i)) ⬝ᵥ (coarseB c 0 L (fun e _ => hc e) *ᵥ fun i => q (σ.symm i)) := by
  have h1 := (coarseB_spec (fun e => c (permuteEdge σ e)) 0 L (fun _ _ => hc _)).2 q
  have h2 := (coarseB_spec c 0 L (fun e _ => hc e)).2 (fun i => q (σ.symm i))
  have hset : {E | ∃ u : Site d → ℝ,
        E = 2 * (q ⬝ᵥ cubeMeanGrad 0 L u) - cubeEnergy (fun e => c (permuteEdge σ e)) 0 L u} =
      {E | ∃ u : Site d → ℝ,
        E = 2 * ((fun i => q (σ.symm i)) ⬝ᵥ cubeMeanGrad 0 L u) - cubeEnergy c 0 L u} := by
    ext E
    constructor
    · rintro ⟨u, rfl⟩
      refine ⟨fun y => u (permuteSite σ.symm y), ?_⟩
      rw [dotProduct_cubeMeanGrad_permute, cubeEnergy_permuteEdge]
    · rintro ⟨v, rfl⟩
      refine ⟨fun y => v (permuteSite σ y), ?_⟩
      rw [cubeEnergy_permuteEdge, ← dotProduct_cubeMeanGrad_permute σ L q]
      simp only [permuteSite_permuteSite_symm]
  rw [hset] at h1
  exact h1.unique h2

end LatticeHC

end
