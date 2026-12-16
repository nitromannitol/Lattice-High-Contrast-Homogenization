import LatticeHC.Support.AppendixA.CoarseDuality
import LatticeHC.Support.AppendixA.DirichletHarmonic
import LatticeHC.Support.WeakNorm.BlockMean

/-!
# The J identity and the mean flux of the Neumann maximizer

The identity (e:J-response): for the Neumann maximizer `u_N(q)` and the Dirichlet minimizer
`u_D(p)`, `ℰ_□(u_N − u_D) = p·A_□ p + q·B_□ q − 2 p·q`, since `ℰ_□(u_N, u_D) = q·𝒢_□(u_D) = q·p`;
and the face-weighted mean flux of `u_N(q)` is `q`, by testing the Neumann Euler–Lagrange equation
with the affine functions.
-/

open LatticeProb Matrix

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- **The `J` identity** (e:J-response): if `u_N` satisfies the Neumann Euler–Lagrange equation
`ℰ_□(u_N, v) = q·𝒢_□(v)` with `ℰ_□(u_N) = q·B_□ q`, and `u_D = p·x` on the vertex boundary with
`ℰ_□(u_D) = p·A_□ p`, then `ℰ_□(u_N − u_D) = p·A_□ p + q·B_□ q − 2 p·q` (expand, and
`ℰ_□(u_N, u_D) = q·𝒢_□(u_D) = q·p` since `u_D` has the boundary values of `p·x`). -/
theorem cubeEnergy_neumann_sub_dirichlet (c : Edge d → ℝ) (z : Site d) {L : ℕ} (hL : 1 ≤ L)
    (hc : ∀ e ∈ edgesOf z L, 0 < c e) (p q : Fin d → ℝ) (uN uD : Site d → ℝ)
    (hN : ∀ v : Site d → ℝ, cubeBilin c z L uN v = q ⬝ᵥ cubeMeanGrad z L v)
    (hNe : cubeEnergy c z L uN = q ⬝ᵥ (coarseB c z L hc *ᵥ q))
    (hDb : ∀ x ∈ vertexBoundary z L, uD x = affine p x)
    (hDe : cubeEnergy c z L uD = p ⬝ᵥ (coarseA c z L hc *ᵥ p)) :
    cubeEnergy c z L (fun x => uN x - uD x) =
      p ⬝ᵥ (coarseA c z L hc *ᵥ p) + q ⬝ᵥ (coarseB c z L hc *ᵥ q) - 2 * (p ⬝ᵥ q) := by
  have hG : cubeMeanGrad z L uD = p := cubeMeanGrad_eq_of_boundary z hL p uD hDb
  have hbil : cubeBilin c z L uN uD = q ⬝ᵥ p := by rw [hN uD, hG]
  rw [cubeEnergy_sub_eq, hbil, hNe, hDe, dotProduct_comm q p]
  ring

/-- **The mean flux of the Neumann maximizer is `q`**: if `ℰ_□(u_N, v) = q·𝒢_□(v)` for every `v`,
then the face-weighted block mean of the flux `c∇u_N` is `q` (test with `v = p'·x`, whose mean
gradient is `p'`). -/
theorem blockMean_flux_neumann (c : Edge d → ℝ) (z : Site d) {L : ℕ} (hL : 1 ≤ L)
    (q : Fin d → ℝ) (uN : Site d → ℝ)
    (hN : ∀ v : Site d → ℝ, cubeBilin c z L uN v = q ⬝ᵥ cubeMeanGrad z L v) :
    blockMean z L (fun e => c e * (uN e.tgt - uN e.src)) = q := by
  classical
  funext j
  have hG : cubeMeanGrad z L (affine (Pi.single j 1)) = Pi.single j 1 :=
    cubeMeanGrad_eq_of_boundary z hL _ _ fun _ _ => rfl
  have h := hN (affine (Pi.single j 1))
  rw [hG, dotProduct_single_one] at h
  rw [← h]
  unfold blockMean cubeBilin
  congr 1
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [affine_tgt_sub_src, Pi.single_apply]
  by_cases hj : e.2 = j <;> simp [hj]
  ring

end LatticeHC

end
