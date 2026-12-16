import LatticeHC.Support.TwoScale.DiscreteSolution
import LatticeProb.Walk.ExteriorDirichlet

/-!
# The Green flow

Step 2 of the proof of `e:general-dirichlet` and `e:general-bracket`: the flow
`I = L^{-1} Σ_{x ∈ U} a_x ∇G₀(· − x)` restricted to the edges of
`{0, …, L}^d`, with `G₀ = srwGreenInf/(2d)`, is supported on those edges and satisfies
`L div I = a` in `openBox d L`, since the discrete Laplacian of `G₀` is the Dirac mass at the
origin.
-/

open LatticeProb

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- The flow `I = L^{-1} Σ_{x ∈ U} a_x ∇G₀(· − x)` restricted to the edges of `{0, …, L}^d`, with
`G₀ = srwGreenInf/(2d)` the lattice Green kernel (Step 2 of the proof of `e:general-dirichlet` and
`e:general-bracket`). -/
def greenFlow (L : ℕ) (a : Site d → ℝ) (e : Edge d) : ℝ :=
  if e ∈ edgesOf (0 : Site d) L then
    ((L : ℝ))⁻¹ * ∑ x ∈ openBox d L, a x *
      ((srwGreenInf d (e.tgt - x) - srwGreenInf d (e.src - x)) / (2 * d))
  else 0

/-- Both edges `(y − e_j, j)` and `(y, j)` at a vertex of the open box lie in the cube. -/
theorem unit_edges_mem_edgesOf_of_mem_openBox {L : ℕ} {y : Site d} (hy : y ∈ openBox d L)
    (j : Fin d) :
    ((y - unit j, j) : Edge d) ∈ edgesOf (0 : Site d) L ∧
      ((y, j) : Edge d) ∈ edgesOf (0 : Site d) L := by
  obtain ⟨hxc, hxb⟩ := (mem_openBox_iff_mem_latticeCube_not_mem_vertexBoundary L y).1 hy
  obtain ⟨h1, h2⟩ := unit_neighbours_mem_latticeCube hxc hxb j
  refine ⟨?_, ?_⟩
  · simp only [edgesOf, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
      Edge.tgt, sub_add_cancel]
    exact ⟨h2, hxc⟩
  · simp only [edgesOf, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
      Edge.tgt]
    exact ⟨hxc, h1⟩

/-- The second differences of the Green kernel `srwGreenInf` sum to `2d` times the Dirac mass at
the origin (`walkOp_srwGreenInf`). -/
theorem sum_second_difference_srwGreenInf (hd : 3 ≤ d) (x : Site d) :
    ∑ j : Fin d, (2 * srwGreenInf d x - srwGreenInf d (x + unit j) - srwGreenInf d (x - unit j))
      = 2 * d * (if x = 0 then 1 else 0) := by
  have h := walkOp_srwGreenInf hd x
  have hd0 : (2 * (d : ℝ)) ≠ 0 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  rw [walkOp, div_eq_iff hd0, nbrSum] at h
  have hsum : ∑ j : Fin d, (2 * srwGreenInf d x - srwGreenInf d (x + unit j)
      - srwGreenInf d (x - unit j)) =
      (d : ℝ) * (2 * srwGreenInf d x) - ∑ j : Fin d,
        (srwGreenInf d (x + unit j) + srwGreenInf d (x - unit j)) := by
    rw [Finset.sum_congr rfl fun j _ => (sub_sub (2 * srwGreenInf d x) _ _)]
    rw [Finset.sum_sub_distrib]
    simp
  rw [hsum, h]
  ring

/-- **The Green flow has divergence `a`**: for `d ≥ 3`,
`greenFlow L a` is supported on the edges of the cube and
`L Σ_j (I(y − e_j, j) − I(y, j)) = a y` at every `y ∈ openBox d L`, because the discrete Laplacian
of `G₀ = srwGreenInf/(2d)` is the Dirac mass at `0` (`walkOp_srwGreenInf`) and all edges at an
interior point lie in the cube. -/
theorem greenFlow_spec (hd : 3 ≤ d) (L : ℕ) (a : Site d → ℝ) :
    (∀ e, e ∉ edgesOf (0 : Site d) L → greenFlow L a e = 0) ∧
      ∀ y ∈ openBox d L,
        (L : ℝ) * ∑ j, (greenFlow L a (y - unit j, j) - greenFlow L a (y, j)) = a y := by
  refine ⟨fun e he => by simp [greenFlow, he], fun y hy => ?_⟩
  have hd0 : (2 * (d : ℝ)) ≠ 0 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hL : (L : ℝ) ≠ 0 := by
    have hy0 := (Fintype.mem_piFinset.1 hy) ⟨0, by omega⟩
    rw [Finset.mem_Ioo] at hy0
    have : (0 : ℤ) < L := by omega
    exact_mod_cast this.ne'
  have hterm : ∀ j : Fin d, greenFlow L a (y - unit j, j) - greenFlow L a (y, j) =
      (L : ℝ)⁻¹ * ∑ x ∈ openBox d L, a x *
        ((2 * srwGreenInf d (y - x) - srwGreenInf d (y - x + unit j)
          - srwGreenInf d (y - x - unit j)) / (2 * d)) := by
    intro j
    obtain ⟨h1, h2⟩ := unit_edges_mem_edgesOf_of_mem_openBox hy j
    rw [greenFlow, if_pos h1, greenFlow, if_pos h2, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Edge.tgt, Edge.src, sub_add_cancel]
    have e1 : y + unit j - x = y - x + unit j := by abel
    have e2 : y - unit j - x = y - x - unit j := by abel
    rw [e1, e2, ← mul_sub]
    ring
  rw [Finset.sum_congr rfl fun j _ => hterm j, ← Finset.mul_sum, Finset.sum_comm]
  have hx : ∀ x ∈ openBox d L, ∑ j : Fin d, a x *
      ((2 * srwGreenInf d (y - x) - srwGreenInf d (y - x + unit j)
        - srwGreenInf d (y - x - unit j)) / (2 * d)) = if y = x then a x else 0 := by
    intro x _
    rw [← Finset.mul_sum, ← Finset.sum_div, sum_second_difference_srwGreenInf hd (y - x)]
    simp only [sub_eq_zero]
    split_ifs
    · field_simp
    · simp
  rw [Finset.sum_congr rfl hx, Finset.sum_ite_eq, if_pos hy]
  field_simp

end LatticeHC

end
