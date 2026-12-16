import LatticeHC.Support.AppendixA.CoarseDefs
import LatticeHC.Support.AppendixA.NeumannOptimizer

/-!
# The Dirichlet minimizer and its Euler–Lagrange equation

For conductances positive on a lattice cube there is a minimizer `u_D` of the energy among functions
equal to `p·x` on the vertex boundary, with `ℰ_□(u_D) = p·A_□ p` and `ℰ_□(u_D, v) = 0` for every `v`
vanishing on the vertex boundary (the first variation along `u_D + t v` vanishes).
-/

open LatticeProb Matrix

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- **The Dirichlet minimizer and its Euler–Lagrange equation**: for conductances positive on the
edges of `□`, there is `u_D` equal to `p·x` on the vertex boundary with `ℰ_□(u_D) = p·A_□ p` and
`ℰ_□(u_D, v) = 0` for every `v` vanishing on the vertex boundary (take a minimizer from
`coarseA_spec`; the first variation along `u_D + t v` vanishes). -/
theorem exists_dirichlet_minimizer (c : Edge d → ℝ) (z : Site d) (L : ℕ)
    (hc : ∀ e ∈ edgesOf z L, 0 < c e) (p : Fin d → ℝ) :
    ∃ u : Site d → ℝ, (∀ x ∈ vertexBoundary z L, u x = affine p x) ∧
      cubeEnergy c z L u = p ⬝ᵥ (coarseA c z L hc *ᵥ p) ∧
      ∀ v : Site d → ℝ, (∀ x ∈ vertexBoundary z L, v x = 0) → cubeBilin c z L u v = 0 := by
  obtain ⟨u, hu, hE⟩ := ((coarseA_spec c z L hc).2 p).1
  refine ⟨u, hu, hE.symm, fun v hv => ?_⟩
  have h : ∀ t : ℝ, 2 * t * (-cubeBilin c z L u v) - t ^ 2 * cubeEnergy c z L v ≤ 0 := by
    intro t
    have h1 := ((coarseA_spec c z L hc).2 p).2
      (⟨fun x => u x + t * v x, fun x hx => by
        show u x + t * v x = _
        rw [hu x hx, hv x hx, mul_zero, add_zero], rfl⟩ :
        _ ∈ {E | ∃ w : Site d → ℝ, (∀ x ∈ vertexBoundary z L, w x = affine p x) ∧
          E = cubeEnergy c z L w})
    rw [cubeEnergy_add_smul_fun, ← hE] at h1
    linarith
  have h0 := eq_zero_of_forall_two_mul_sub_sq_mul_le_zero _ _ h
  linarith

end LatticeHC

end
