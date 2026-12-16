import LatticeHC.Support.AppendixA.OptimizerPair
import LatticeHC.Support.WeakNorm.BlockMean
import LatticeHC.Support.WeakNorm.CutoffEnergyPointwise

/-!
# Flux coarse-graining for functions harmonic in the cube

The lattice form of AK25 (2.37) states that for `w` harmonic at the vertices of `□` off its vertex
boundary, `(p'·(c∇w)_□)² ≤ (p'·A_□ p') ℰ_□(w)`, since `p'·(c∇w)_□ = ℰ_□(w, p'·x) = ℰ_□(w,
u_D(p'))` by Green's formula, then Cauchy–Schwarz.
-/

open LatticeProb Matrix

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- **The pairing of a vector with the block mean of the flux is a cube bilinear form**:
`p'·(c∇w)_□ = ℰ_□(w, p'·x)`. -/
theorem dotProduct_blockMean_flux_eq_cubeBilin (c : Edge d → ℝ) (z : Site d) (L : ℕ)
    (p' : Fin d → ℝ) (w : Site d → ℝ) :
    p' ⬝ᵥ blockMean z L (fun e => c e * (w e.tgt - w e.src)) =
      cubeBilin c z L w (affine p') := by
  classical
  unfold cubeBilin
  rw [← Finset.sum_fiberwise (edgesOf z L) (fun e => e.2), dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [blockMean, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [affine_tgt_sub_src, (Finset.mem_filter.1 he).2]
  ring

/-- **Flux coarse-graining for functions harmonic in the cube** (the lattice form of AK25 (2.37)):
if `w` is harmonic at the vertices of `□` off its vertex boundary, then `(p'·(c∇w)_□)² ≤ (p'·A_□ p')
ℰ_□(w)`. Route: `p'·(c∇w)_□ = ℰ_□(w, p'·x) = ℰ_□(w, u_D(p'))` (Green's formula, since `p'·x −
u_D(p')` vanishes on the vertex boundary), then Cauchy–Schwarz and `ℰ_□(u_D(p')) = p'·A_□ p'`. -/
theorem sq_dotProduct_blockMean_flux_le (c : Edge d → ℝ) (z : Site d) (L : ℕ)
    (hc : ∀ e ∈ edgesOf z L, 0 < c e) (p' : Fin d → ℝ) (w : Site d → ℝ)
    (hw : ∀ x ∈ latticeCube z L, x ∉ vertexBoundary z L → condLaplacian c w x = 0) :
    (p' ⬝ᵥ blockMean z L (fun e => c e * (w e.tgt - w e.src))) ^ 2 ≤
      (p' ⬝ᵥ (coarseA c z L hc *ᵥ p')) * cubeEnergy c z L w := by
  obtain ⟨uD, hDb, hDe, -⟩ := exists_dirichlet_minimizer c z L hc p'
  have hG : cubeBilin c z L (fun x => affine p' x - uD x) w = 0 :=
    cubeBilin_eq_zero_of_harmonic c z L _ w (fun x hx => by rw [hDb x hx, sub_self]) hw
  rw [cubeBilin_sub_left, sub_eq_zero] at hG
  have hb : p' ⬝ᵥ blockMean z L (fun e => c e * (w e.tgt - w e.src)) = cubeBilin c z L w uD := by
    rw [dotProduct_blockMean_flux_eq_cubeBilin, cubeBilin_comm, hG, cubeBilin_comm]
  have hcs := abs_cubeBilin_le_sqrt_mul_sqrt c z L hc w uD
  have hw0 := cubeEnergy_nonneg c z L hc w
  have hD0 := cubeEnergy_nonneg c z L hc uD
  have hsq : cubeBilin c z L w uD ^ 2 ≤ cubeEnergy c z L w * cubeEnergy c z L uD := by
    rw [← sq_abs]
    calc |cubeBilin c z L w uD| ^ 2
        ≤ (Real.sqrt (cubeEnergy c z L w) * Real.sqrt (cubeEnergy c z L uD)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hcs 2
      _ = cubeEnergy c z L w * cubeEnergy c z L uD := by
          rw [mul_pow, Real.sq_sqrt hw0, Real.sq_sqrt hD0]
  rw [hb, mul_comm]
  rwa [hDe] at hsq

end LatticeHC

end
