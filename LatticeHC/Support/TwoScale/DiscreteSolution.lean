import LatticeHC.Support.TwoScale.DirichletProblem
import LatticeHC.Support.TwoScale.DiscreteVsContinuum

/-!
# The discrete Dirichlet problem for the homogenized operator

The vertices of `{0, …, L}^d` off its vertex boundary are exactly `openBox d L`, and for `D > 0`
there is `ū` vanishing outside `openBox d L` with `L² D Σ_i (2ū(x) − ū(x + e_i) − ū(x − e_i)) =
g(x)` in `openBox d L` (the Green-function solution with unit conductances).
-/

open LatticeProb

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- Scaling a function by a constant scales the second-difference sum by the same constant, and the
sum is the conductance Laplacian for unit conductances. -/
theorem sum_second_difference_smul_eq_mul_condLaplacian (k : ℝ) (v : Site d → ℝ) (x : Site d) :
    ∑ i, (2 * (k * v x) - k * v (x + unit i) - k * v (x - unit i)) =
      k * condLaplacian (fun _ => (1 : ℝ)) v x := by
  unfold condLaplacian
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **The interior of a lattice cube**: the vertices of `{0, …, L}^d` off its vertex boundary are
exactly the points of `openBox d L = {1, …, L − 1}^d` (for `d ≥ 1`). -/
theorem mem_openBox_iff_mem_latticeCube_not_mem_vertexBoundary (L : ℕ)
    (x : Site d) :
    x ∈ openBox d L ↔ x ∈ latticeCube (0 : Site d) L ∧ x ∉ vertexBoundary 0 L := by
  constructor
  · intro hx
    refine mem_latticeCube_and_not_mem_vertexBoundary_of_coord fun i => ?_
    have := Finset.mem_Ioo.1 ((Fintype.mem_piFinset.1 hx) i)
    omega
  · rintro ⟨hx, hxb⟩
    refine Fintype.mem_piFinset.2 fun i => Finset.mem_Ioo.2 ?_
    have := coord_of_mem_latticeCube_of_not_mem_vertexBoundary hx hxb i
    omega

/-- **The discrete Dirichlet problem for the homogenized operator**: for `D > 0` and any
right side `g`, there is `ū` vanishing outside `openBox d L` with
`L² D Σ_i (2ū(x) − ū(x + e_i) − ū(x − e_i)) = g(x)` in `openBox d L`: take the Green-function
solution with unit conductances (`condLaplacian_dirichletGreen`), whose conductance Laplacian is
this second-difference sum, divided by `L² D`. -/
theorem exists_discrete_dirichlet_solution (hd : 1 ≤ d) (L : ℕ) (D : ℝ) (hD : 0 < D)
    (g : Site d → ℝ) :
    ∃ ū : Site d → ℝ, (∀ x, x ∉ openBox d L → ū x = 0) ∧
      ∀ x ∈ openBox d L,
        (L : ℝ) ^ 2 * D * ∑ i, (2 * ū x - ū (x + unit i) - ū (x - unit i)) = g x := by
  classical
  set k : ℝ := ((L : ℝ) ^ 2 * D)⁻¹ with hk
  refine ⟨fun y => k * ∑ z ∈ openBox d L, dirichletGreen (fun _ => (1 : ℝ)) (openBox d L) y z *
    g z, fun x hx => ?_, fun x hx => ?_⟩
  · have h0 : ∀ z, dirichletGreen (fun _ => (1 : ℝ)) (openBox d L) x z = 0 := fun z => by
      simp [dirichletGreen, hx]
    simp [h0]
  · have hL : (L : ℝ) ≠ 0 := by
      have h1 := Finset.mem_Ioo.1 ((Fintype.mem_piFinset.1 hx) ⟨0, hd⟩)
      have h2 : (0 : ℤ) < L := h1.1.trans h1.2
      exact_mod_cast (by omega : L ≠ 0)
    rw [sum_second_difference_smul_eq_mul_condLaplacian k (fun y => ∑ z ∈ openBox d L,
      dirichletGreen (fun _ => (1 : ℝ)) (openBox d L) y z * g z) x,
      condLaplacian_dirichletGreen hd _ (fun _ => one_pos) (openBox d L) g x hx, hk]
    field_simp

end LatticeHC

end
