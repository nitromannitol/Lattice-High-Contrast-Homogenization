import LatticeHC.Support.TwoScale.DiscreteMaxPrinciple
import LatticeHC.Support.TwoScale.TaylorLaplacian
import LatticeHC.Support.TwoScale.UnitCube
import LatticeHC.Support.WeakNorm.CutoffCube

/-!
# The discrete solution is close to the continuum one

If `u ∈ C⁴` solves `−DΔu = f` in the unit cube with zero boundary values and fourth coordinate
derivatives bounded by `K`, and `ū` solves the discrete problem
`L² D Σ_i(2ū(x) − ū(x + e_i) − ū(x − e_i)) = f(x/L)` with zero vertex-boundary values, then
`|ū(x) − u(x/L)| ≤ dK/(96L²)`: Taylor's formula and the discrete maximum principle.
-/

open LatticeProb

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- The embedding `ℤ^d → ℝ^d` is additive. -/
theorem toEuc_add (x y : Site d) : toEuc (x + y) = toEuc x + toEuc y := by
  ext i
  simp [toEuc]

/-- The embedding `ℤ^d → ℝ^d` respects subtraction. -/
theorem toEuc_sub (x y : Site d) : toEuc (x - y) = toEuc x - toEuc y := by
  ext i
  simp [toEuc]

/-- The embedding of the lattice unit vector `e_i` is the standard basis vector. -/
theorem toEuc_unit (i : Fin d) : toEuc (unit i) = EuclideanSpace.single i 1 := by
  ext j
  by_cases h : j = i
  · subst h; simp [toEuc, unit]
  · simp [toEuc, unit, h]

/-- Rescaling the neighbour `x + e_i` by `1/L` moves the rescaled point by `(1/L) e_i`. -/
theorem inv_smul_toEuc_add_unit (L : ℕ) (x : Site d) (i : Fin d) :
    (L : ℝ)⁻¹ • toEuc (x + unit i) =
      (L : ℝ)⁻¹ • toEuc x + (L : ℝ)⁻¹ • EuclideanSpace.single i 1 := by
  rw [toEuc_add, toEuc_unit, smul_add]

/-- Rescaling the neighbour `x - e_i` by `1/L` moves the rescaled point by `-(1/L) e_i`. -/
theorem inv_smul_toEuc_sub_unit (L : ℕ) (x : Site d) (i : Fin d) :
    (L : ℝ)⁻¹ • toEuc (x - unit i) =
      (L : ℝ)⁻¹ • toEuc x - (L : ℝ)⁻¹ • EuclideanSpace.single i 1 := by
  rw [toEuc_sub, toEuc_unit, smul_sub]

/-- The `i`-th coordinate of the rescaled point `x/L` is `x_i / L`. -/
theorem coord_inv_smul_toEuc (L : ℕ) (x : Site d) (i : Fin d) :
    ((L : ℝ)⁻¹ • toEuc x) i = (x i : ℝ) / L := by
  simp [toEuc, div_eq_inv_mul]

/-- Every coordinate of a vertex of `{0, …, L}^d` off the vertex boundary lies in
`{1, …, L - 1}`. -/
theorem coord_of_mem_latticeCube_of_not_mem_vertexBoundary {L : ℕ} {x : Site d}
    (hx : x ∈ latticeCube (0 : Site d) L) (hxb : x ∉ vertexBoundary 0 L) (i : Fin d) :
    1 ≤ x i ∧ x i + 1 ≤ (L : ℤ) := by
  obtain ⟨h1, h2⟩ := unit_neighbours_mem_latticeCube hx hxb i
  have a1 := ((mem_latticeCube_iff_coord 0 _ L).1 h2 i).1
  have a2 := ((mem_latticeCube_iff_coord 0 _ L).1 h1 i).2
  simp only [Pi.sub_apply, Pi.add_apply, unit, Pi.single_eq_same, Pi.zero_apply] at a1 a2
  omega

/-- A vertex on the vertex boundary of `{0, …, L}^d` has a coordinate equal to `0` or `L`. -/
theorem exists_coord_eq_of_mem_vertexBoundary {L : ℕ} {x : Site d}
    (hx : x ∈ vertexBoundary (0 : Site d) L) : ∃ i, x i = 0 ∨ x i = (L : ℤ) := by
  have hxc : x ∈ latticeCube (0 : Site d) L := (Finset.mem_filter.1 hx).1
  by_contra hcon
  push Not at hcon
  refine (mem_latticeCube_and_not_mem_vertexBoundary_of_coord (N := L) (x := x) fun i => ?_).2 hx
  have := (mem_latticeCube_iff_coord 0 x L).1 hxc i
  have h0 := (hcon i).1
  have hL := (hcon i).2
  simp only [Pi.zero_apply] at this
  omega

/-- **The discrete solution is close to the continuum one**: let `u ∈ C⁴(ℝ^d)` satisfy
`−DΔu = f` in `Q = (0,1)^d`, `u = 0` on `∂Q`, with fourth coordinate derivatives bounded by `K`,
and let `ū` vanish on the vertex boundary of `{0, …, L}^d` and satisfy
`L² D Σ_i (2ū(x) − ū(x + e_i) − ū(x − e_i)) = f(x/L)` at the other vertices. Then
`|ū(x) − u(x/L)| ≤ dK/(96 L²)` on the cube: the difference vanishes on the vertex
boundary (where `x/L ∈ ∂Q`), its discrete Laplacian is the Taylor remainder of order four at mesh
`1/L` (at most `dK/(12L⁴)`, since `−DΔu = f` cancels the main term), and the discrete maximum
principle applies. -/
theorem abs_discrete_sub_continuum_le (hd : 1 ≤ d) (L : ℕ) (hL : 1 ≤ L) (D : ℝ) (hD : 0 < D)
    (f u : Euc d → ℝ) (hu : ContDiff ℝ 4 u) (K : ℝ)
    (hK : ∀ (y : Euc d) (i : Fin d), |iteratedFDeriv ℝ 4 u y
      ![EuclideanSpace.single i 1, EuclideanSpace.single i 1, EuclideanSpace.single i 1,
        EuclideanSpace.single i 1]| ≤ K)
    (hΔ : ∀ z ∈ unitCube d, -(D * laplacianSum u z) = f z)
    (hu0 : ∀ z ∈ closure (unitCube d) \ unitCube d, u z = 0)
    (ū : Site d → ℝ) (hū0 : ∀ x ∈ vertexBoundary (0 : Site d) L, ū x = 0)
    (hū : ∀ x ∈ latticeCube (0 : Site d) L, x ∉ vertexBoundary 0 L →
      (L : ℝ) ^ 2 * D * ∑ i, (2 * ū x - ū (x + unit i) - ū (x - unit i)) =
        f ((L : ℝ)⁻¹ • toEuc x)) :
    ∀ x ∈ latticeCube (0 : Site d) L, |ū x - u ((L : ℝ)⁻¹ • toEuc x)| ≤ d * K / (96 * L ^ 2) := by
  intro x hx
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0 ⟨0, hd⟩)
  set v : Site d → ℝ := fun y => ū y - u ((L : ℝ)⁻¹ • toEuc y) with hv
  have hzero : ∀ y ∈ vertexBoundary (0 : Site d) L, v y = 0 := by
    intro y hy
    have hyc : y ∈ latticeCube (0 : Site d) L := (Finset.mem_filter.1 hy).1
    obtain ⟨j, hj⟩ := exists_coord_eq_of_mem_vertexBoundary hy
    have hu1 : u ((L : ℝ)⁻¹ • toEuc y) = 0 := by
      refine hu0 _ ⟨closedCube_subset_closure_unitCube fun i => ?_, fun hz => ?_⟩
      · obtain ⟨h1, h2⟩ := (mem_latticeCube_iff_coord 0 y L).1 hyc i
        simp only [Pi.zero_apply, zero_add] at h1 h2
        have h1' : (0 : ℝ) ≤ y i := by exact_mod_cast h1
        have h2' : (y i : ℝ) ≤ L := by exact_mod_cast h2
        rw [coord_inv_smul_toEuc]
        exact ⟨by positivity, (div_le_one hLpos).2 h2'⟩
      · have := hz j
        rw [coord_inv_smul_toEuc] at this
        rcases hj with hj | hj
        · rw [hj] at this
          simp at this
        · rw [hj] at this
          simp [hLpos.ne'] at this
    simp only [hv, hū0 y hy, hu1, sub_zero]
  have hlap : ∀ y ∈ latticeCube (0 : Site d) L, y ∉ vertexBoundary 0 L →
      |∑ i, (2 * v y - v (y + unit i) - v (y - unit i))| ≤ d * K / (12 * (L : ℝ) ^ 4) := by
    intro y hy hyb
    have hzQ : (L : ℝ)⁻¹ • toEuc y ∈ unitCube d := by
      intro i
      obtain ⟨h1, h2⟩ := coord_of_mem_latticeCube_of_not_mem_vertexBoundary hy hyb i
      have h1' : (1 : ℝ) ≤ y i := by exact_mod_cast h1
      have h2' : (y i : ℝ) + 1 ≤ L := by exact_mod_cast h2
      rw [coord_inv_smul_toEuc]
      exact ⟨by positivity, (div_lt_one hLpos).2 (by linarith)⟩
    have h1 := hΔ _ hzQ
    have h2 := hū y hy hyb
    have h3 := abs_sum_secondDiff_add_sq_mul_laplacianSum_le u hu K hK
      ((L : ℝ)⁻¹ • toEuc y) (L : ℝ)⁻¹
    have hsum : ∑ i, (2 * v y - v (y + unit i) - v (y - unit i)) =
        ∑ i, (2 * ū y - ū (y + unit i) - ū (y - unit i)) -
          ∑ i, (2 * u ((L : ℝ)⁻¹ • toEuc y) -
            u ((L : ℝ)⁻¹ • toEuc y + (L : ℝ)⁻¹ • EuclideanSpace.single i 1) -
            u ((L : ℝ)⁻¹ • toEuc y - (L : ℝ)⁻¹ • EuclideanSpace.single i 1)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hv, inv_smul_toEuc_add_unit, inv_smul_toEuc_sub_unit]
      ring
    set T := ∑ i, (2 * u ((L : ℝ)⁻¹ • toEuc y) -
            u ((L : ℝ)⁻¹ • toEuc y + (L : ℝ)⁻¹ • EuclideanSpace.single i 1) -
            u ((L : ℝ)⁻¹ • toEuc y - (L : ℝ)⁻¹ • EuclideanSpace.single i 1)) with hT
    set S := ∑ i, (2 * ū y - ū (y + unit i) - ū (y - unit i)) with hS
    set Δ := laplacianSum u ((L : ℝ)⁻¹ • toEuc y) with hΔdef
    have hSΔ : S = -((L : ℝ)⁻¹ ^ 2 * Δ) := by
      have h4 : (L : ℝ) ^ 2 * D * S = -(D * Δ) := h2.trans h1.symm
      field_simp
      nlinarith [h4, hD]
    have h5 : ∑ i, (2 * v y - v (y + unit i) - v (y - unit i)) = -(T + (L : ℝ)⁻¹ ^ 2 * Δ) := by
      rw [hsum, hSΔ]
      ring
    rw [h5, abs_neg]
    refine h3.trans (le_of_eq ?_)
    field_simp
  have key := abs_le_of_abs_discreteLaplacian_le hd L v (d * K / (12 * (L : ℝ) ^ 4))
    (by positivity) hzero hlap x hx
  calc |ū x - u ((L : ℝ)⁻¹ • toEuc x)| = |v x| := rfl
    _ ≤ d * K / (12 * (L : ℝ) ^ 4) * (L : ℝ) ^ 2 / 8 := key
    _ = d * K / (96 * (L : ℝ) ^ 2) := by field_simp; ring

end LatticeHC

end
