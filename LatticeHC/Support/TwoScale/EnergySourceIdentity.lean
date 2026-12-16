import LatticeHC.Support.TwoScale.BracketGap

/-!
# The discrete energy of the homogenized solution

Step 3 of the proof of `e:general-dirichlet` and `e:general-bracket`: if `ū` vanishes outside
`openBox d L` and solves `L² D Σ_i (2ū(x) − ū(x + e_i) − ū(x − e_i)) = F(x)` there, then `⟨F, ū⟩_L =
L² D cubeAvg(|∇ū|²)`, by summation by parts.
-/

open LatticeProb

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- **The discrete energy of the homogenized solution** (Step 3 of the proof of
`e:general-dirichlet` and `e:general-bracket`): if `ū` vanishes outside `openBox d L` and
`L² D Σ_i (2ū(x) − ū(x + e_i) − ū(x − e_i)) = F(x)` in `openBox d L`, then
`⟨F, ū⟩_L = L^{−d} Σ_{U} F ū = L² D cubeAvg (|∇ū|²)` (summation by parts; the face weight is `1`
wherever `∇ū ≠ 0`, since `ū` vanishes off the open box). -/
theorem source_pairing_eq_energy (L : ℕ) (D : ℝ) (ū F : Site d → ℝ)
    (hū0 : ∀ x, x ∉ openBox d L → ū x = 0)
    (hū : ∀ x ∈ openBox d L,
      (L : ℝ) ^ 2 * D * ∑ i, (2 * ū x - ū (x + unit i) - ū (x - unit i)) = F x) :
    ((L : ℝ) ^ d)⁻¹ * ∑ x ∈ openBox d L, F x * ū x =
      (L : ℝ) ^ 2 * D * cubeAvg 0 L (fun e => (ū e.tgt - ū e.src) ^ 2) := by
  classical
  have hlap : ∀ x, ∑ i, (2 * ū x - ū (x + unit i) - ū (x - unit i)) =
      condLaplacian (fun _ => (1 : ℝ)) ū x := fun x => by
    unfold condLaplacian
    exact Finset.sum_congr rfl fun i _ => by ring
  have hS : ∀ x (j : Fin d), (x ∈ openBox d L ∨ x + unit j ∈ openBox d L) →
      x ∈ latticeCube (0 : Site d) L := fun x j hx =>
    mem_latticeCube_of_mem_openBox_or_add_unit_mem_openBox j hx
  have hsum : ∑ x ∈ openBox d L, F x * ū x =
      (L : ℝ) ^ 2 * D *
        ∑ x ∈ openBox d L, ū x * condLaplacian (fun _ => (1 : ℝ)) ū x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [← hū x hx, hlap x]
    ring
  have hparts := sum_mul_condLaplacian_eq_sum_gradient_mul (fun _ => (1 : ℝ)) (openBox d L)
    (latticeCube (0 : Site d) L) ū ū hū0 hS
  have hcube := cubeAvg_sq_gradient_eq_sum_latticeCube (fun _ => (1 : ℝ)) L ū hū0
  simp only [one_mul, ← sq] at hparts hcube
  rw [hcube, hsum, hparts]
  ring

end LatticeHC

end
