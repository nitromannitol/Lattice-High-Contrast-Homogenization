import LatticeHC.Support.AppendixA.CoarseDefs
import LatticeHC.Support.Lattice.Membership
import LatticeHC.Support.AppendixA.FaceWeight
import LatticeHC.Support.AppendixA.Sandwich

/-!
# The coarse-grained matrices under reflections

Reflecting a coordinate of the lattice conjugates the quadratic forms of `A_□` and `B_□` by the
reflection (the point symmetry used for the scalar means in `p:finite-range` (i)).
-/

universe u

open MeasureTheory ProbabilityTheory Filter Topology LatticeProb Matrix
open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- The reflection of a site shifted by `e_i`: the shift is reversed if `i = k`. -/
private lemma reflectSite_add_unit (k i : Fin d) (x : Site d) :
    reflectSite k (x + unit i) =
      if i = k then reflectSite k x - unit i else reflectSite k x + unit i := by
  funext j
  by_cases hj : j = k <;> by_cases hi : i = k <;> by_cases hji : j = i <;>
    simp_all [reflectSite, unit]
  omega

/-- The reflection of a site shifted by `-e_i`: the shift is reversed if `i = k`. -/
private lemma reflectSite_sub_unit (k i : Fin d) (x : Site d) :
    reflectSite k (x - unit i) =
      if i = k then reflectSite k x + unit i else reflectSite k x - unit i := by
  funext j
  by_cases hj : j = k <;> by_cases hi : i = k <;> by_cases hji : j = i <;>
    simp_all [reflectSite, unit]
  omega

/-- The reflection in the coordinate `k` maps the cube `{0, …, L}^d` onto its translate
`z' + {0, …, L}^d`, `z' = -L e_k`. -/
private lemma reflectSite_mem_latticeCube_iff {k : Fin d} {L : ℕ} {z' : Site d}
    (hz : ∀ i, z' i = if i = k then -(L : ℤ) else 0) (x : Site d) :
    reflectSite k x ∈ latticeCube z' L ↔ x ∈ latticeCube 0 L := by
  rw [mem_latticeCube_iff_coord, mem_latticeCube_iff_coord]
  refine forall_congr' fun i => ?_
  by_cases h : i = k
  · simp only [reflectSite, hz, h, if_true, Pi.zero_apply]
    omega
  · simp only [reflectSite, hz, h, if_false, Pi.zero_apply]

/-- The reflection maps the vertex boundary of a cube onto that of the cube it is mapped to. -/
private lemma reflectSite_mem_vertexBoundary {k : Fin d} {L : ℕ} {z z'' : Site d}
    (h : ∀ y, y ∈ latticeCube z L ↔ reflectSite k y ∈ latticeCube z'' L) {x : Site d}
    (hx : x ∈ vertexBoundary z L) : reflectSite k x ∈ vertexBoundary z'' L := by
  classical
  simp only [vertexBoundary, Finset.mem_filter] at hx ⊢
  obtain ⟨hxc, y, hy, hyc⟩ := hx
  refine ⟨(h x).1 hxc, reflectSite k y, ?_, fun hh => hyc ((h y).2 hh)⟩
  simp only [nbrFinset, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton] at hy ⊢
  obtain ⟨i, hi | hi⟩ := hy
  · refine ⟨i, ?_⟩
    rw [hi, reflectSite_add_unit]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  · refine ⟨i, ?_⟩
    rw [hi, reflectSite_sub_unit]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- The reflection of an edge keeps its direction. -/
private lemma reflectEdge_snd (k : Fin d) (e : Edge d) : (reflectEdge k e).2 = e.2 := by
  by_cases h : e.2 = k
  · rw [reflectEdge, if_pos h]
    exact h.symm
  · rw [reflectEdge, if_neg h]

/-- The initial endpoint of the reflected edge. -/
private lemma reflectEdge_src (k : Fin d) (e : Edge d) :
    (reflectEdge k e).src = if e.2 = k then reflectSite k e.tgt else reflectSite k e.src := by
  by_cases h : e.2 = k
  · rw [reflectEdge, if_pos h, if_pos h]
    show reflectSite k e.1 - unit k = reflectSite k (e.1 + unit e.2)
    rw [reflectSite_add_unit, if_pos h, h]
  · rw [reflectEdge, if_neg h, if_neg h]
    rfl

/-- The final endpoint of the reflected edge. -/
private lemma reflectEdge_tgt (k : Fin d) (e : Edge d) :
    (reflectEdge k e).tgt = if e.2 = k then reflectSite k e.src else reflectSite k e.tgt := by
  by_cases h : e.2 = k
  · rw [reflectEdge, if_pos h, if_pos h]
    show reflectSite k e.1 - unit k + unit k = reflectSite k e.1
    rw [sub_add_cancel]
  · rw [reflectEdge, if_neg h, if_neg h]
    show reflectSite k e.1 + unit e.2 = reflectSite k (e.1 + unit e.2)
    rw [reflectSite_add_unit, if_neg h]

/-- The reflection of edges is an involution. -/
private lemma reflectEdge_reflectEdge (k : Fin d) (e : Edge d) :
    reflectEdge k (reflectEdge k e) = e := by
  refine Prod.ext ?_ (by rw [reflectEdge_snd, reflectEdge_snd])
  have h := reflectEdge_src k (reflectEdge k e)
  rw [reflectEdge_snd] at h
  by_cases hk : e.2 = k
  · rw [if_pos hk, reflectEdge_tgt k e, if_pos hk, reflectSite_reflectSite_eq_self] at h
    exact h
  · rw [if_neg hk, reflectEdge_src k e, if_neg hk, reflectSite_reflectSite_eq_self] at h
    exact h

/-- A coordinate of the base point of the reflected edge, other than the direction of the edge,
is the reflected coordinate. -/
private lemma reflectEdge_fst_apply_of_ne (k : Fin d) {e : Edge d} {i : Fin d} (hi : i ≠ e.2) :
    (reflectEdge k e).1 i = reflectSite k e.1 i := by
  by_cases h : e.2 = k
  · rw [reflectEdge, if_pos h]
    have hik : i ≠ k := h ▸ hi
    simp [unit, hik]
  · rw [reflectEdge, if_neg h]

/-- The reflection of edges maps the edges of `{0, …, L}^d` onto those of `z' + {0, …, L}^d`. -/
private lemma reflectEdge_mem_edgesOf_iff {k : Fin d} {L : ℕ} {z' : Site d}
    (hz : ∀ i, z' i = if i = k then -(L : ℤ) else 0) (e : Edge d) :
    reflectEdge k e ∈ edgesOf z' L ↔ e ∈ edgesOf 0 L := by
  rw [mem_edgesOf_iff_endpoints_mem, mem_edgesOf_iff_endpoints_mem, reflectEdge_src,
    reflectEdge_tgt]
  by_cases hk : e.2 = k
  · simp only [if_pos hk, reflectSite_mem_latticeCube_iff hz]
    exact and_comm
  · simp only [if_neg hk, reflectSite_mem_latticeCube_iff hz]

/-- The face weight is preserved by the reflection of the cube and of the edge. -/
private lemma faceWeight_reflectEdge {k : Fin d} {L : ℕ} {z' : Site d}
    (hz : ∀ i, z' i = if i = k then -(L : ℤ) else 0) (e : Edge d) :
    faceWeight z' L (reflectEdge k e) = faceWeight 0 L e := by
  unfold faceWeight faceCount
  congr 2
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, reflectEdge_snd]
  by_cases hi : i = e.2
  · simp [hi]
  · refine and_congr_right fun _ => ?_
    rw [reflectEdge_fst_apply_of_ne k hi]
    by_cases hik : i = k
    · simp only [reflectSite, hz, hik, if_true, Pi.zero_apply]
      omega
    · simp only [reflectSite, hz, hik, if_false, Pi.zero_apply]

/-- The gradient of `u ∘ r_k` along the reflected edge is that of `u` along the edge, with the
sign reversed if the edge points in the direction `k`. -/
private lemma reflectEdge_diff {k : Fin d} (u : Site d → ℝ) (e : Edge d) :
    u (reflectSite k (reflectEdge k e).tgt) - u (reflectSite k (reflectEdge k e).src) =
      if e.2 = k then -(u e.tgt - u e.src) else u e.tgt - u e.src := by
  rw [reflectEdge_tgt, reflectEdge_src]
  by_cases hk : e.2 = k
  · simp only [if_pos hk, reflectSite_reflectSite_eq_self]
    ring
  · simp only [if_neg hk, reflectSite_reflectSite_eq_self]

/-- The energy of `u` on `{0, …, L}^d` for the reflected conductances is the energy of
`u ∘ r_k` on the reflected cube `z' + {0, …, L}^d`. -/
private lemma cubeEnergy_reflect {k : Fin d} {L : ℕ} {z' : Site d}
    (hz : ∀ i, z' i = if i = k then -(L : ℤ) else 0) (c : Edge d → ℝ) (u : Site d → ℝ) :
    cubeEnergy (fun e => c (reflectEdge k e)) 0 L u =
      cubeEnergy c z' L (fun x => u (reflectSite k x)) := by
  unfold cubeEnergy
  congr 1
  refine Finset.sum_nbij' (reflectEdge k) (reflectEdge k) ?_ ?_ ?_ ?_ ?_
  · intro e he
    exact (reflectEdge_mem_edgesOf_iff hz e).2 he
  · intro f hf
    refine (reflectEdge_mem_edgesOf_iff hz _).1 ?_
    rwa [reflectEdge_reflectEdge]
  · intro e _
    exact reflectEdge_reflectEdge k e
  · intro f _
    exact reflectEdge_reflectEdge k f
  · intro e _
    dsimp only
    rw [faceWeight_reflectEdge hz, reflectEdge_diff]
    by_cases hk : e.2 = k
    · simp only [if_pos hk]
      ring
    · simp only [if_neg hk]

/-- The pairing of `r_k q` with the mean gradient of `u ∘ r_k` on the reflected cube is the
pairing of `q` with the mean gradient of `u` on `{0, …, L}^d`. -/
private lemma dotProduct_cubeMeanGrad_reflect {k : Fin d} {L : ℕ} {z' : Site d}
    (hz : ∀ i, z' i = if i = k then -(L : ℤ) else 0) (q : Fin d → ℝ) (u : Site d → ℝ) :
    (fun i => if i = k then -q i else q i) ⬝ᵥ
        cubeMeanGrad z' L (fun x => u (reflectSite k x)) =
      q ⬝ᵥ cubeMeanGrad 0 L u := by
  rw [dotProduct_cubeMeanGrad_eq_sum_edgesOf, dotProduct_cubeMeanGrad_eq_sum_edgesOf]
  congr 1
  refine (Finset.sum_nbij' (reflectEdge k) (reflectEdge k) ?_ ?_ ?_ ?_ ?_).symm
  · intro e he
    exact (reflectEdge_mem_edgesOf_iff hz e).2 he
  · intro f hf
    refine (reflectEdge_mem_edgesOf_iff hz _).1 ?_
    rwa [reflectEdge_reflectEdge]
  · intro e _
    exact reflectEdge_reflectEdge k e
  · intro f _
    exact reflectEdge_reflectEdge k f
  · intro e _
    rw [faceWeight_reflectEdge hz, reflectEdge_diff, reflectEdge_snd]
    by_cases hk : e.2 = k
    · simp only [if_pos hk]
      ring
    · simp only [if_neg hk]

/-- The affine function of `p` at a reflected site is the affine function of the reflected `p`. -/
private lemma affine_reflectSite (k : Fin d) (p : Fin d → ℝ) (x : Site d) :
    affine p (reflectSite k x) = affine (fun i => if i = k then -p i else p i) x := by
  unfold affine
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i = k <;> simp [reflectSite, h]

/-- The affine function of the reflected `p` at a reflected site is the affine function of `p`. -/
private lemma affine_reflect_reflectSite (k : Fin d) (p : Fin d → ℝ) (x : Site d) :
    affine (fun i => if i = k then -p i else p i) (reflectSite k x) = affine p x := by
  unfold affine
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i = k <;> simp [reflectSite, h]

/-- The competitors for `A_□` on `{0, …, L}^d` with reflected conductances and boundary data `p`
correspond, through `u ↦ u ∘ r_k`, to those on the reflected cube with boundary data `r_k p`. -/
private lemma coarseA_competitors_reflect {k : Fin d} {L : ℕ} {z' : Site d}
    (hz : ∀ i, z' i = if i = k then -(L : ℤ) else 0) (c : Edge d → ℝ) (p : Fin d → ℝ) :
    {E | ∃ u : Site d → ℝ, (∀ x ∈ vertexBoundary 0 L, u x = affine p x) ∧
        E = cubeEnergy (fun e => c (reflectEdge k e)) 0 L u} =
      {E | ∃ u : Site d → ℝ,
        (∀ x ∈ vertexBoundary z' L, u x = affine (fun i => if i = k then -p i else p i) x) ∧
        E = cubeEnergy c z' L u} := by
  have h0 : ∀ y, y ∈ latticeCube 0 L ↔ reflectSite k y ∈ latticeCube z' L := fun y =>
    (reflectSite_mem_latticeCube_iff hz y).symm
  have h1 : ∀ y, y ∈ latticeCube z' L ↔ reflectSite k y ∈ latticeCube 0 L := fun y => by
    rw [← reflectSite_mem_latticeCube_iff hz (reflectSite k y), reflectSite_reflectSite_eq_self]
  ext E
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨fun x => u (reflectSite k x), fun x hx => ?_, cubeEnergy_reflect hz c u⟩
    show u (reflectSite k x) = _
    rw [hu (reflectSite k x) (reflectSite_mem_vertexBoundary h1 hx), affine_reflectSite]
  · rintro ⟨v, hv, rfl⟩
    refine ⟨fun x => v (reflectSite k x), fun x hx => ?_, ?_⟩
    · show v (reflectSite k x) = _
      rw [hv (reflectSite k x) (reflectSite_mem_vertexBoundary h0 hx),
        affine_reflect_reflectSite]
    · rw [cubeEnergy_reflect hz c (fun x => v (reflectSite k x))]
      simp only [reflectSite_reflectSite_eq_self]

/-- The competitors for `B_□` on `{0, …, L}^d` with reflected conductances and direction `q`
correspond, through `u ↦ u ∘ r_k`, to those on the reflected cube with direction `r_k q`. -/
private lemma coarseB_competitors_reflect {k : Fin d} {L : ℕ} {z' : Site d}
    (hz : ∀ i, z' i = if i = k then -(L : ℤ) else 0) (c : Edge d → ℝ) (q : Fin d → ℝ) :
    {E | ∃ u : Site d → ℝ,
        E = 2 * (q ⬝ᵥ cubeMeanGrad 0 L u) - cubeEnergy (fun e => c (reflectEdge k e)) 0 L u} =
      {E | ∃ u : Site d → ℝ,
        E = 2 * ((fun i => if i = k then -q i else q i) ⬝ᵥ cubeMeanGrad z' L u) -
          cubeEnergy c z' L u} := by
  ext E
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨fun x => u (reflectSite k x), ?_⟩
    rw [dotProduct_cubeMeanGrad_reflect hz, cubeEnergy_reflect hz]
  · rintro ⟨v, rfl⟩
    refine ⟨fun x => v (reflectSite k x), ?_⟩
    have h1 := dotProduct_cubeMeanGrad_reflect hz q (fun x => v (reflectSite k x))
    have h2 := cubeEnergy_reflect hz c (fun x => v (reflectSite k x))
    simp only [reflectSite_reflectSite_eq_self] at h1 h2
    rw [← h1, h2]

/-- **Covariance of `A_□` under a reflection** (`□ = {0,…,L}^d`): the reflection in the
coordinate `k` maps `□` onto its translate `z' + □`, `z' = -L e_k`, the edge `e` to
`reflectEdge k e` (reversing the orientation of the edges in direction `k`, which does not change
`|∇u|²`), the face weights to themselves, and `affine p` to `affine (r_k p)`. Same route as
`coarseA_form_permute`. -/
theorem coarseA_form_reflect (k : Fin d) (c : Edge d → ℝ) (hc : ∀ e, 0 < c e) (L : ℕ)
    (p : Fin d → ℝ) :
    p ⬝ᵥ (coarseA (fun e => c (reflectEdge k e)) 0 L (fun _ _ => hc _) *ᵥ p) =
      (fun i => if i = k then -p i else p i) ⬝ᵥ
        (coarseA c (fun i => if i = k then -(L : ℤ) else 0) L (fun e _ => hc e) *ᵥ
          fun i => if i = k then -p i else p i) := by
  have h1 := (coarseA_spec (fun e => c (reflectEdge k e)) 0 L (fun _ _ => hc _)).2 p
  have h2 := (coarseA_spec c (fun i => if i = k then -(L : ℤ) else 0) L (fun e _ => hc e)).2
    (fun i => if i = k then -p i else p i)
  rw [coarseA_competitors_reflect (z' := fun i => if i = k then -(L : ℤ) else 0)
    (fun _ => rfl) c p] at h1
  exact h1.unique h2

/-- **Covariance of `B_□` under a reflection**: as `coarseA_form_reflect` for `A_□` (the `k`-th
component of `cubeMeanGrad` changes sign). -/
theorem coarseB_form_reflect (k : Fin d) (c : Edge d → ℝ) (hc : ∀ e, 0 < c e) (L : ℕ)
    (q : Fin d → ℝ) :
    q ⬝ᵥ (coarseB (fun e => c (reflectEdge k e)) 0 L (fun _ _ => hc _) *ᵥ q) =
      (fun i => if i = k then -q i else q i) ⬝ᵥ
        (coarseB c (fun i => if i = k then -(L : ℤ) else 0) L (fun e _ => hc e) *ᵥ
          fun i => if i = k then -q i else q i) := by
  have h1 := (coarseB_spec (fun e => c (reflectEdge k e)) 0 L (fun _ _ => hc _)).2 q
  have h2 := (coarseB_spec c (fun i => if i = k then -(L : ℤ) else 0) L (fun e _ => hc e)).2
    (fun i => if i = k then -q i else q i)
  rw [coarseB_competitors_reflect (z' := fun i => if i = k then -(L : ℤ) else 0)
    (fun _ => rfl) c q] at h1
  exact h1.unique h2

end LatticeHC

end
