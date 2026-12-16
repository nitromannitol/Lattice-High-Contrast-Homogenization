import LatticeHC.Support.AppendixA.CoarseDefs
import LatticeHC.Support.AppendixA.CoarseDuality
import LatticeHC.Support.Lattice.Subdivision
import LatticeHC.Support.Lattice.Membership

/-!
# The subadditivity of the coarse-grained matrices

For `□_n = {0, …, 3^n}^d` and its children `3^k y + □_k`, `y ∈ {0, …, 3^{n-k} - 1}^d`, at scale
`k ≤ n`, the matrices `A_{□_n}` and `B_{□_n}` are at most the averages over the children of the
children's matrices (the upper bound in `(e:matrix-sandwich)`). The face weights
add under subdivision. For A, glue the children's minimizers: they agree with `p · x` on the shared
faces. For B, split the dual functional of any `u` on `□_n` into the children's functionals.
-/

namespace LatticeHC

open LatticeProb Matrix

variable {d : ℕ}

/-- The corner `z y = m y` of a child is the translate `0 + m y` of the zero corner, the form in
which the subdivision lemmas of `Subdivision` are stated. -/
private lemma corner_eq_zero_add (m : ℕ) (z : (Fin d → ℕ) → Site d)
    (hz : ∀ y i, z y i = (m : ℤ) * (y i : ℤ)) (y : Fin d → ℕ) :
    z y = 0 + fun i => (m : ℤ) * (y i : ℤ) := by
  funext i
  simp [hz]

/-- Weighted edge sums add under subdivision: `Σ_{e ⊂ □_n} w_{□_n}(e) f(e)` is the sum over the
children of `Σ_{e ⊂ child} w_child(e) f(e)`. It is `sum_weighted_edgesOf_children` at the corner
`0`, for children with corners `z y = m y`. -/
private lemma sum_weighted_edgesOf_eq (m N : ℕ) (hm : 1 ≤ m) (hN : 1 ≤ N)
    (z : (Fin d → ℕ) → Site d) (hz : ∀ y i, z y i = (m : ℤ) * (y i : ℤ)) (f : Edge d → ℝ) :
    ∑ e ∈ edgesOf 0 (m * N), faceWeight 0 (m * N) e * f e =
      ∑ y ∈ Fintype.piFinset fun _ : Fin d => Finset.range N,
        ∑ e ∈ edgesOf (z y) m, faceWeight (z y) m e * f e := by
  simp only [corner_eq_zero_add m z hz]
  exact sum_weighted_edgesOf_children 0 m N hm hN f

/-- The pairing of `q` with the mean gradient is one weighted sum over the edges. -/
lemma dotProduct_cubeMeanGrad_eq_sum_edgesOf (z : Site d) (L : ℕ) (q : Fin d → ℝ) (u : Site d → ℝ) :
    q ⬝ᵥ cubeMeanGrad z L u = ((L : ℝ) ^ d)⁻¹ *
      ∑ e ∈ edgesOf z L, faceWeight z L e * (q e.2 * (u e.tgt - u e.src)) := by
  classical
  rw [← Finset.sum_fiberwise (edgesOf z L) (fun e => e.2), dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [cubeMeanGrad, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [(Finset.mem_filter.1 he).2]
  ring

/-- The energy of `□_n` is the average of the energies of the children. -/
private lemma cubeEnergy_eq_avg (c : Edge d → ℝ) (m N : ℕ) (hm : 1 ≤ m) (hN : 1 ≤ N)
    (z : (Fin d → ℕ) → Site d) (hz : ∀ y i, z y i = (m : ℤ) * (y i : ℤ)) (u : Site d → ℝ) :
    cubeEnergy c 0 (m * N) u = ((N : ℝ) ^ d)⁻¹ *
      ∑ y ∈ Fintype.piFinset fun _ : Fin d => Finset.range N, cubeEnergy c (z y) m u := by
  have hB := sum_weighted_edgesOf_eq m N hm hN z hz (fun e => c e * (u e.tgt - u e.src) ^ 2)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  simp only [cubeEnergy, mul_assoc] at hB ⊢
  rw [hB, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  push_cast
  rw [mul_pow, mul_inv]
  ring

/-- The pairing of `q` with the mean gradient of `□_n` is the average of those of the children. -/
private lemma dotProduct_cubeMeanGrad_eq_avg (m N : ℕ) (hm : 1 ≤ m) (hN : 1 ≤ N)
    (z : (Fin d → ℕ) → Site d) (hz : ∀ y i, z y i = (m : ℤ) * (y i : ℤ)) (q : Fin d → ℝ)
    (u : Site d → ℝ) :
    q ⬝ᵥ cubeMeanGrad 0 (m * N) u = ((N : ℝ) ^ d)⁻¹ *
      ∑ y ∈ Fintype.piFinset fun _ : Fin d => Finset.range N, q ⬝ᵥ cubeMeanGrad (z y) m u := by
  have hB := sum_weighted_edgesOf_eq m N hm hN z hz (fun e => q e.2 * (u e.tgt - u e.src))
  simp only [dotProduct_cubeMeanGrad_eq_sum_edgesOf]
  rw [hB, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  push_cast
  rw [mul_pow, mul_inv]
  ring


/-- `q · B_{□_n} q` is at most the average of the children's `q · B q`. -/
private lemma dotProduct_coarseB_le_avg_of_children (c : Edge d → ℝ) (hc : ∀ e, 0 < c e) (m N : ℕ)
    (hm : 1 ≤ m) (hN : 1 ≤ N) (z : (Fin d → ℕ) → Site d)
    (hz : ∀ y i, z y i = (m : ℤ) * (y i : ℤ)) (q : Fin d → ℝ) :
    q ⬝ᵥ (coarseB c 0 (m * N) (fun e _ => hc e) *ᵥ q) ≤ ((N : ℝ) ^ d)⁻¹ *
      ∑ y ∈ Fintype.piFinset fun _ : Fin d => Finset.range N,
        q ⬝ᵥ (coarseB c (z y) m (fun e _ => hc e) *ᵥ q) := by
  obtain ⟨u, hu⟩ := ((coarseB_spec c 0 (m * N) (fun e _ => hc e)).2 q).1
  rw [hu, cubeEnergy_eq_avg c m N hm hN z hz, dotProduct_cubeMeanGrad_eq_avg m N hm hN z hz]
  have hsum : ∑ y ∈ Fintype.piFinset fun _ : Fin d => Finset.range N,
      (2 * (q ⬝ᵥ cubeMeanGrad (z y) m u) - cubeEnergy c (z y) m u) ≤
      ∑ y ∈ Fintype.piFinset fun _ : Fin d => Finset.range N,
        q ⬝ᵥ (coarseB c (z y) m (fun e _ => hc e) *ᵥ q) :=
    Finset.sum_le_sum fun y _ =>
      ((coarseB_spec c (z y) m (fun e _ => hc e)).2 q).2 ⟨u, rfl⟩
  have hnn : 0 ≤ ((N : ℝ) ^ d)⁻¹ := by positivity
  calc 2 * (((N : ℝ) ^ d)⁻¹ * ∑ y ∈ Fintype.piFinset fun _ : Fin d => Finset.range N,
          q ⬝ᵥ cubeMeanGrad (z y) m u) -
        ((N : ℝ) ^ d)⁻¹ * ∑ y ∈ Fintype.piFinset fun _ : Fin d => Finset.range N,
          cubeEnergy c (z y) m u
      = ((N : ℝ) ^ d)⁻¹ * ∑ y ∈ Fintype.piFinset fun _ : Fin d => Finset.range N,
          (2 * (q ⬝ᵥ cubeMeanGrad (z y) m u) - cubeEnergy c (z y) m u) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum hnn


/-- A site of a sub-cube on the vertex boundary of the big cube is on the vertex boundary of the
sub-cube. -/
lemma mem_vertexBoundary_of_mem_subcube {z z' : Site d} {L L' : ℕ} {x : Site d}
    (hsub : latticeCube z' L' ⊆ latticeCube z L) (hx : x ∈ latticeCube z' L')
    (hb : x ∈ vertexBoundary z L) : x ∈ vertexBoundary z' L' := by
  classical
  simp only [vertexBoundary, Finset.mem_filter] at hb ⊢
  obtain ⟨-, y, hy, hy'⟩ := hb
  exact ⟨hx, y, hy, fun h => hy' (hsub h)⟩

/-- A site common to two distinct children lies on the vertex boundary of each. -/
private lemma mem_vertexBoundary_child (m : ℕ) (z : (Fin d → ℕ) → Site d)
    (hz : ∀ y i, z y i = (m : ℤ) * (y i : ℤ)) {y y' : Fin d → ℕ} (hne : y ≠ y') {x : Site d}
    (hx : x ∈ latticeCube (z y) m) (hx' : x ∈ latticeCube (z y') m) :
    x ∈ vertexBoundary (z y) m := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  have hx0 := hx
  rw [mem_latticeCube_iff_coord] at hx hx'
  obtain ⟨a, b⟩ := hx i
  obtain ⟨a', b'⟩ := hx' i
  simp only [hz] at a b a' b'
  rcases lt_or_gt_of_ne hi with h | h
  · have h1 : (y i : ℤ) + 1 ≤ y' i := by exact_mod_cast h
    have h2 : (m : ℤ) * (y i + 1) ≤ m * y' i := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg m)
    refine mem_vertexBoundary_of_unit_not_mem hx0 i (Or.inl ?_)
    rw [mem_latticeCube_iff_coord]
    intro hh
    have := (hh i).2
    rw [add_unit_apply_coord, if_pos rfl, hz] at this
    nlinarith
  · have h1 : (y' i : ℤ) + 1 ≤ y i := by exact_mod_cast h
    have h2 : (m : ℤ) * (y' i + 1) ≤ m * y i := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg m)
    refine mem_vertexBoundary_of_unit_not_mem hx0 i (Or.inr ?_)
    rw [mem_latticeCube_iff_coord]
    intro hh
    have := (hh i).1
    simp only [Pi.sub_apply, unit, Pi.single_eq_same, hz] at this
    nlinarith


/-- `p · A_{□_n} p` is at most the average of the children's `p · A p`: the children's minimizers
glue to a competitor on `□_n`. -/
private lemma dotProduct_coarseA_le_avg_of_children (c : Edge d → ℝ) (hc : ∀ e, 0 < c e) (m N : ℕ)
    (hm : 1 ≤ m) (hN : 1 ≤ N) (z : (Fin d → ℕ) → Site d)
    (hz : ∀ y i, z y i = (m : ℤ) * (y i : ℤ)) (p : Fin d → ℝ) :
    p ⬝ᵥ (coarseA c 0 (m * N) (fun e _ => hc e) *ᵥ p) ≤ ((N : ℝ) ^ d)⁻¹ *
      ∑ y ∈ Fintype.piFinset fun _ : Fin d => Finset.range N,
        p ⬝ᵥ (coarseA c (z y) m (fun e _ => hc e) *ᵥ p) := by
  classical
  have hy : ∀ y ∈ Fintype.piFinset fun _ : Fin d => Finset.range N,
      ∃ v : Site d → ℝ, (∀ x ∈ vertexBoundary (z y) m, v x = affine p x) ∧
        p ⬝ᵥ (coarseA c (z y) m (fun e _ => hc e) *ᵥ p) = cubeEnergy c (z y) m v :=
    fun y _ => ((coarseA_spec c (z y) m (fun e _ => hc e)).2 p).1
  choose! v hv using hy
  let u : Site d → ℝ := fun x =>
    if h : ∃ y ∈ Fintype.piFinset (fun _ : Fin d => Finset.range N), x ∈ latticeCube (z y) m
    then v h.choose x else 0
  have hu : ∀ y ∈ Fintype.piFinset (fun _ : Fin d => Finset.range N),
      ∀ x ∈ latticeCube (z y) m, u x = v y x := by
    intro y hy x hx
    have h : ∃ y ∈ Fintype.piFinset (fun _ : Fin d => Finset.range N),
        x ∈ latticeCube (z y) m := ⟨y, hy, hx⟩
    have hu' : u x = v h.choose x := dif_pos h
    obtain ⟨hy', hx'⟩ := h.choose_spec
    rw [hu']
    by_cases heq : h.choose = y
    · rw [heq]
    · rw [(hv h.choose hy').1 x (mem_vertexBoundary_child m z hz heq hx' hx),
        (hv y hy).1 x (mem_vertexBoundary_child m z hz (Ne.symm heq) hx hx')]
  have hbd : ∀ x ∈ vertexBoundary 0 (m * N), u x = affine p x := by
    intro x hx
    have hxc : x ∈ latticeCube 0 (m * N) := (Finset.mem_filter.1 hx).1
    obtain ⟨y, hy, hxy⟩ := exists_subdivision_child_of_mem_latticeCube 0 m N hN hxc
    rw [← corner_eq_zero_add m z hz y] at hxy
    have hsub : latticeCube (z y) m ⊆ latticeCube 0 (m * N) := by
      rw [corner_eq_zero_add m z hz y]
      exact latticeCube_subdivision_child_subset 0 m N hy
    rw [hu y hy x hxy]
    exact (hv y hy).1 x (mem_vertexBoundary_of_mem_subcube hsub hxy hx)
  have hE : cubeEnergy c 0 (m * N) u = ((N : ℝ) ^ d)⁻¹ *
      ∑ y ∈ Fintype.piFinset fun _ : Fin d => Finset.range N,
        p ⬝ᵥ (coarseA c (z y) m (fun e _ => hc e) *ᵥ p) := by
    rw [cubeEnergy_eq_avg c m N hm hN z hz]
    congr 1
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [(hv y hy).2]
    exact cubeEnergy_congr fun x hx => hu y hy x hx
  rw [← hE]
  exact ((coarseA_spec c 0 (m * N) (fun e _ => hc e)).2 p).2 ⟨u, hbd, rfl⟩

/-- `p · A_{□_n} p` is at most the average over the children at scale `k` of `p · A_□ p`. -/
theorem dotProduct_coarseA_le_avg (c : Edge d → ℝ) (hc : ∀ e, 0 < c e) {k n : ℕ} (hkn : k ≤ n)
    (p : Fin d → ℝ) :
    p ⬝ᵥ (coarseA c 0 (3 ^ n) (fun e _ => hc e) *ᵥ p) ≤
      ((3 : ℝ) ^ (d * (n - k)))⁻¹ *
        ∑ y ∈ Fintype.piFinset fun _ : Fin d => Finset.range (3 ^ (n - k)),
          p ⬝ᵥ (coarseA c (fun i => (3 ^ k * y i : ℤ)) (3 ^ k) (fun e _ => hc e) *ᵥ p) := by
  have hm : 1 ≤ 3 ^ k := Nat.one_le_pow _ _ (by norm_num)
  have hN : 1 ≤ 3 ^ (n - k) := Nat.one_le_pow _ _ (by norm_num)
  have hM : 3 ^ n = 3 ^ k * 3 ^ (n - k) := by rw [← pow_add, Nat.add_sub_cancel' hkn]
  have key := dotProduct_coarseA_le_avg_of_children c hc (3 ^ k) (3 ^ (n - k)) hm hN
    (fun y i => (3 ^ k * y i : ℤ)) (fun y i => by push_cast; rfl) p
  have hfac : (((3 ^ (n - k) : ℕ) : ℝ) ^ d)⁻¹ = ((3 : ℝ) ^ (d * (n - k)))⁻¹ := by
    push_cast
    rw [← pow_mul, mul_comm]
  rw [← hM, hfac] at key
  exact key

/-- `q · B_{□_n} q` is at most the average over the children at scale `k` of `q · B_□ q`. -/
theorem dotProduct_coarseB_le_avg (c : Edge d → ℝ) (hc : ∀ e, 0 < c e) {k n : ℕ} (hkn : k ≤ n)
    (q : Fin d → ℝ) :
    q ⬝ᵥ (coarseB c 0 (3 ^ n) (fun e _ => hc e) *ᵥ q) ≤
      ((3 : ℝ) ^ (d * (n - k)))⁻¹ *
        ∑ y ∈ Fintype.piFinset fun _ : Fin d => Finset.range (3 ^ (n - k)),
          q ⬝ᵥ (coarseB c (fun i => (3 ^ k * y i : ℤ)) (3 ^ k) (fun e _ => hc e) *ᵥ q) := by
  have hm : 1 ≤ 3 ^ k := Nat.one_le_pow _ _ (by norm_num)
  have hN : 1 ≤ 3 ^ (n - k) := Nat.one_le_pow _ _ (by norm_num)
  have hM : 3 ^ n = 3 ^ k * 3 ^ (n - k) := by rw [← pow_add, Nat.add_sub_cancel' hkn]
  have key := dotProduct_coarseB_le_avg_of_children c hc (3 ^ k) (3 ^ (n - k)) hm hN
    (fun y i => (3 ^ k * y i : ℤ)) (fun y i => by push_cast; rfl) q
  have hfac : (((3 ^ (n - k) : ℕ) : ℝ) ^ d)⁻¹ = ((3 : ℝ) ^ (d * (n - k)))⁻¹ := by
    push_cast
    rw [← pow_mul, mul_comm]
  rw [← hM, hfac] at key
  exact key

end LatticeHC
