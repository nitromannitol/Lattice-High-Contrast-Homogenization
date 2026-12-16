import LatticeHC.Support.AppendixA.OptimizerPair
import LatticeHC.Support.Lattice.Membership
import LatticeHC.Support.WeakNorm.CutoffIdentity
import LatticeHC.Support.WeakNorm.Multiscale

/-!
# The cutoff identity on a cube

For `φ` harmonic at the vertices of `{0, …,
N}^d` off its vertex boundary and `ψ` vanishing outside `{1, …, N − 1}^d`, the face-weighted average
of `ψ(tgt e) c_e |∇φ(e)|²` is minus that of `(φ(src e) − m)∇ψ(e) · c_e∇φ(e)`, for every constant
`m`: every edge where a summand is nonzero has an endpoint in the support of `ψ`, hence lies in the
cube and in no face.
-/

open LatticeProb

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- A site all of whose coordinates lie in `{1, …, N − 1}` lies in the cube `{0, …, N}^d` and off
its vertex boundary. -/
theorem mem_latticeCube_and_not_mem_vertexBoundary_of_coord {N : ℕ} {x : Site d}
    (hx : ∀ i, 1 ≤ x i ∧ x i + 1 ≤ (N : ℤ)) :
    x ∈ latticeCube (0 : Site d) N ∧ x ∉ vertexBoundary 0 N := by
  classical
  refine ⟨(mem_latticeCube_iff_coord _ _ N).2 fun i => ?_, fun h => ?_⟩
  · have := hx i
    simp only [Pi.zero_apply]
    omega
  · unfold vertexBoundary at h
    obtain ⟨y, hy, hyc⟩ := (Finset.mem_filter.1 h).2
    simp only [nbrFinset, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] at hy
    obtain ⟨i, hi⟩ := hy
    apply hyc
    rw [mem_latticeCube_iff_coord]
    intro k
    have hk := hx k
    rcases hi with rfl | rfl
    · rw [add_unit_apply_coord]
      simp only [Pi.zero_apply]
      split_ifs <;> omega
    · simp only [Pi.sub_apply, unit, Pi.zero_apply]
      by_cases hki : k = i
      · subst hki
        simp only [Pi.single_eq_same]
        omega
      · simp only [Pi.single_eq_of_ne hki]
        omega

/-- If `ψ` vanishes outside `{1, …, N − 1}^d` and `ψ` is nonzero at an endpoint of an edge, then the
edge lies in `{0, …, N}^d` and in no face of it. -/
theorem mem_edgesOf_and_faceWeight_eq_one_of_cutoff_ne_zero {N : ℕ} {ψ : Site d → ℝ}
    (hψ : ∀ x, ψ x ≠ 0 → ∀ i, 1 ≤ x i ∧ x i + 1 ≤ (N : ℤ)) {e : Edge d}
    (he : ψ e.src ≠ 0 ∨ ψ e.tgt ≠ 0) :
    e ∈ edgesOf 0 N ∧ faceWeight 0 N e = 1 := by
  obtain ⟨x, j⟩ := e
  rcases he with he | he
  · obtain ⟨h1, h2⟩ := mem_latticeCube_and_not_mem_vertexBoundary_of_coord (hψ _ he)
    refine ⟨?_, faceWeight_eq_one_of_endpoint h1 h2 (Or.inr rfl)⟩
    simp only [edgesOf, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
      Edge.tgt]
    exact ⟨h1, (unit_neighbours_mem_latticeCube h1 h2 j).1⟩
  · obtain ⟨h1, h2⟩ := mem_latticeCube_and_not_mem_vertexBoundary_of_coord (hψ _ he)
    refine ⟨?_, faceWeight_eq_one_of_endpoint h1 h2 (Or.inl rfl)⟩
    simp only [edgesOf, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
      Edge.tgt]
    refine ⟨?_, h1⟩
    have := (unit_neighbours_mem_latticeCube h1 h2 j).2
    simpa [Edge.tgt] using this

/-- For an edge function vanishing at the edges both of whose endpoints are outside the support of
`ψ`, the face-weighted sum over the edges of `{0, …, N}^d` is the unweighted sum over the edges
`(x, j)` with `x ∈ {0, …, N}^d`. -/
theorem sum_edgesOf_faceWeight_mul_eq_sum_latticeCube {N : ℕ} {ψ : Site d → ℝ}
    (hψ : ∀ x, ψ x ≠ 0 → ∀ i, 1 ≤ x i ∧ x i + 1 ≤ (N : ℤ)) (f : Edge d → ℝ)
    (hf : ∀ e : Edge d, ψ e.src = 0 → ψ e.tgt = 0 → f e = 0) :
    ∑ e ∈ edgesOf 0 N, faceWeight 0 N e * f e =
      ∑ x ∈ latticeCube (0 : Site d) N, ∑ j : Fin d, f (x, j) := by
  classical
  rw [← Finset.sum_product' (f := fun x j => f (x, j))]
  have hsub : edgesOf (0 : Site d) N ⊆ latticeCube (0 : Site d) N ×ˢ Finset.univ :=
    Finset.filter_subset _ _
  have hvanish : ∀ e : Edge d, e ∈ latticeCube (0 : Site d) N ×ˢ Finset.univ →
      e ∉ edgesOf 0 N → f e = 0 := fun e _ hn => by
    by_contra hne
    apply hn
    refine (mem_edgesOf_and_faceWeight_eq_one_of_cutoff_ne_zero hψ ?_).1
    by_contra hcon
    simp only [not_or, not_not] at hcon
    exact hne (hf e hcon.1 hcon.2)
  rw [Finset.sum_subset hsub fun e he hn => by rw [hvanish e he hn, mul_zero]]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h : ψ e.src = 0 ∧ ψ e.tgt = 0
  · rw [hf e h.1 h.2, mul_zero]
  · have := (mem_edgesOf_and_faceWeight_eq_one_of_cutoff_ne_zero hψ (e := e) (by tauto)).2
    rw [this, one_mul]

/-- **The cutoff identity on a cube**: if
`φ` is harmonic at the vertices of `□ = {0, …, N}^d` off its vertex boundary and `ψ` vanishes
outside `{1, …, N − 1}^d`, then for every constant `m` the face-weighted average of
`ψ(tgt e) c_e |∇φ(e)|²` equals minus that of `F G`, with `F(e) = (φ(src e) − m) ∇ψ(e)` and
`G(e) = c_e ∇φ(e)` (summation by parts against `ψ(φ − m)`; every edge where the summands do not
vanish lies in no face of `□`). -/
theorem cubeAvg_cutoff_energy_eq (c : Edge d → ℝ) (N : ℕ) (φ ψ : Site d → ℝ) (m : ℝ)
    (hφ : ∀ x ∈ latticeCube (0 : Site d) N, x ∉ vertexBoundary 0 N →
      condLaplacian c φ x = 0)
    (hψ : ∀ x, ψ x ≠ 0 → ∀ i, 1 ≤ x i ∧ x i + 1 ≤ (N : ℤ)) :
    cubeAvg 0 N (fun e => ψ e.tgt * c e * (φ e.tgt - φ e.src) ^ 2) =
      -cubeAvg 0 N (fun e =>
        ((φ e.src - m) * (ψ e.tgt - ψ e.src)) * (c e * (φ e.tgt - φ e.src))) := by
  classical
  have key := sum_cutoff_energy_eq c ((latticeCube (0 : Site d) N).filter
      (fun x => x ∉ vertexBoundary 0 N)) (latticeCube (0 : Site d) N) φ ψ m
    (fun x hx => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
      exact hφ x h1 h2)
    (fun x hx => by
      by_contra hne
      exact hx (Finset.mem_filter.2 (mem_latticeCube_and_not_mem_vertexBoundary_of_coord
        (hψ x hne))))
    (fun x j hx => by
      rcases hx with hx | hx
      · exact (Finset.mem_filter.1 hx).1
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
        simpa using (unit_neighbours_mem_latticeCube h1 h2 j).2)
  unfold cubeAvg
  rw [sum_edgesOf_faceWeight_mul_eq_sum_latticeCube hψ _ (fun e h1 h2 => by
      simp only [h2, zero_mul]),
    sum_edgesOf_faceWeight_mul_eq_sum_latticeCube hψ _ (fun e h1 h2 => by
      simp only [h1, h2, sub_self, mul_zero, zero_mul])]
  simp only [Edge.tgt, Edge.src]
  rw [key]
  ring

end LatticeHC

end
