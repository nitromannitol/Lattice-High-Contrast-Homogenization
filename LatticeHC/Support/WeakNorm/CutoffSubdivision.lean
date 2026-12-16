import LatticeHC.Support.AppendixA.Additivity
import LatticeHC.Support.Lattice.Subdivision

/-!
# The cutoff-weighted energy under subdivision

If the cutoff `ψ` is within `η` of a constant `ψ_y` on each child of a subdivided cube, the
face-weighted energy of `u` weighted by `ψ` at the tip of each edge is within `η ℰ_□(u)` of
`avg_y ψ_y ℰ_y(u)`, because the face weights add over the children.
-/

open LatticeProb

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- On one cube, the energy sum weighted by `ψ` at the tip of each edge differs from the constant
`a` times the unweighted energy sum by at most `η` times the latter, if `ψ` is within `η` of `a` on
the vertices of the cube. -/
theorem abs_sum_weighted_tgt_sub_const_mul_le (c : Edge d → ℝ) (hc : ∀ e, 0 < c e) (z : Site d)
    (L : ℕ) (u ψ : Site d → ℝ) (a η : ℝ) (hψ : ∀ x ∈ latticeCube z L, |ψ x - a| ≤ η) :
    |∑ e ∈ edgesOf z L, faceWeight z L e * (ψ e.tgt * c e * (u e.tgt - u e.src) ^ 2) -
        a * ∑ e ∈ edgesOf z L, faceWeight z L e * (c e * (u e.tgt - u e.src) ^ 2)| ≤
      η * ∑ e ∈ edgesOf z L, faceWeight z L e * (c e * (u e.tgt - u e.src) ^ 2) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e he => ?_)
  have hnn : 0 ≤ faceWeight z L e * (c e * (u e.tgt - u e.src) ^ 2) :=
    mul_nonneg (faceWeight_nonneg z L e) (mul_nonneg (hc e).le (sq_nonneg _))
  have heq : faceWeight z L e * (ψ e.tgt * c e * (u e.tgt - u e.src) ^ 2) -
      a * (faceWeight z L e * (c e * (u e.tgt - u e.src) ^ 2)) =
      (faceWeight z L e * (c e * (u e.tgt - u e.src) ^ 2)) * (ψ e.tgt - a) := by ring
  rw [heq, abs_mul, abs_of_nonneg hnn, mul_comm η]
  exact mul_le_mul_of_nonneg_left (hψ e.tgt (Finset.mem_filter.1 he).2) hnn

/-- **The cutoff-weighted energy is the average of the children's energies up to the oscillation
of the cutoff**: subdivide `□ = Z + {0, …, mN}^d` into its children; if `ψ` differs by at most
`η` from a constant `ψ_y` on the vertices of child `y`, then the face-weighted energy of `u`
weighted by `ψ` at the tip of each edge differs from `avg_y ψ_y ℰ_y(u)` by at most `η ℰ_□(u)`. -/
theorem abs_cutoff_energy_sub_avg_le (c : Edge d → ℝ) (hc : ∀ e, 0 < c e) (Z : Site d)
    (m N : ℕ) (hm : 1 ≤ m) (hN : 1 ≤ N) (u ψ : Site d → ℝ) (ψc : (Fin d → ℕ) → ℝ) (η : ℝ)
    (hψ : ∀ y ∈ Fintype.piFinset (fun _ : Fin d => Finset.range N),
      ∀ x ∈ latticeCube (Z + fun i => (m : ℤ) * (y i : ℤ)) m, |ψ x - ψc y| ≤ η) :
    |(((m * N : ℕ) : ℝ) ^ d)⁻¹ * ∑ e ∈ edgesOf Z (m * N),
        faceWeight Z (m * N) e * ψ e.tgt * c e * (u e.tgt - u e.src) ^ 2 -
      ((N : ℝ) ^ d)⁻¹ * ∑ y ∈ Fintype.piFinset (fun _ : Fin d => Finset.range N),
        ψc y * cubeEnergy c (Z + fun i => (m : ℤ) * (y i : ℤ)) m u| ≤
      η * cubeEnergy c Z (m * N) u := by
  set P := Fintype.piFinset (fun _ : Fin d => Finset.range N) with hP
  set K : ℝ := ((N : ℝ) ^ d)⁻¹ * ((m : ℝ) ^ d)⁻¹ with hK
  have hKm : (((m * N : ℕ) : ℝ) ^ d)⁻¹ = K := by
    push_cast
    rw [mul_pow, mul_inv, mul_comm]
  have hK0 : 0 ≤ K := by positivity
  have h1 := sum_weighted_edgesOf_children Z m N hm hN
    (fun e => ψ e.tgt * c e * (u e.tgt - u e.src) ^ 2)
  have h2 : ∑ e ∈ edgesOf Z (m * N),
        faceWeight Z (m * N) e * ψ e.tgt * c e * (u e.tgt - u e.src) ^ 2 =
      ∑ y ∈ P, ∑ e ∈ edgesOf (Z + fun i => (m : ℤ) * (y i : ℤ)) m,
        faceWeight (Z + fun i => (m : ℤ) * (y i : ℤ)) m e *
          (ψ e.tgt * c e * (u e.tgt - u e.src) ^ 2) := by
    rw [← h1]
    exact Finset.sum_congr rfl fun e _ => by ring
  have h3 : ((N : ℝ) ^ d)⁻¹ * ∑ y ∈ P,
        ψc y * cubeEnergy c (Z + fun i => (m : ℤ) * (y i : ℤ)) m u =
      K * ∑ y ∈ P, ψc y * ∑ e ∈ edgesOf (Z + fun i => (m : ℤ) * (y i : ℤ)) m,
        faceWeight (Z + fun i => (m : ℤ) * (y i : ℤ)) m e * (c e * (u e.tgt - u e.src) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [cubeEnergy, hK, mul_assoc]
    ring
  have h4 : cubeEnergy c Z (m * N) u = K * ∑ y ∈ P,
      ∑ e ∈ edgesOf (Z + fun i => (m : ℤ) * (y i : ℤ)) m,
        faceWeight (Z + fun i => (m : ℤ) * (y i : ℤ)) m e * (c e * (u e.tgt - u e.src) ^ 2) := by
    rw [← avg_cubeEnergy_children c Z m N hm hN u, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [cubeEnergy, hK, mul_assoc]
  rw [hKm, h2, h3, h4, ← mul_sub, abs_mul, abs_of_nonneg hK0, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ hK0
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y hy => ?_)
  exact abs_sum_weighted_tgt_sub_const_mul_le c hc _ m u ψ (ψc y) η (hψ y hy)

end LatticeHC

end
