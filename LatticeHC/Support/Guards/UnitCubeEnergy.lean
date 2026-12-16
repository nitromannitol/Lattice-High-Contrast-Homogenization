import LatticeHC.Support.Lattice.Membership

/-!
# The energy of affine data on a cube of side one

The discrete gradient of the affine function `x ↦ p · x` along an edge `e` is the component
`p_{j(e)}` of `p` in the direction of `e`. Consequently the energy `ℰ_□` of affine data on a cube
`□ = z + {0, 1}^d` of side one is the explicit face-weighted sum
`Σ_{e ⊂ □} w_□(e) c_e p_{j(e)}²`, the normalisation `L^{-d}` being `1` for `L = 1`.

The statement of `cubeEnergy_one_affine` keeps the summand of `cubeEnergy` verbatim:
`faceWeight z 1 e * c e * (p e.2) ^ 2`, summed over `edgesOf z 1`.
-/

namespace LatticeHC

open LatticeProb

variable {d : ℕ}

noncomputable section

/-- The discrete gradient of the affine function `x ↦ p · x` along an edge is the component of `p`
in the direction of the edge. -/
theorem affine_tgt_sub_affine_src (p : Fin d → ℝ) (e : Edge d) :
    affine p e.tgt - affine p e.src = p e.2 := by
  simp only [affine, Edge.tgt, Edge.src, ← Finset.sum_sub_distrib, ← mul_sub,
    add_unit_apply_coord]
  simp

/-- The energy of affine data on a cube of side one is the face-weighted sum of the conductances
times the squared components of the slope: `ℰ_□(p · x) = Σ_{e ⊂ □} w_□(e) c_e p_{j(e)}²`. -/
theorem cubeEnergy_one_affine (c : Edge d → ℝ) (z : Site d) (p : Fin d → ℝ) :
    cubeEnergy c z 1 (affine p) = ∑ e ∈ edgesOf z 1, faceWeight z 1 e * c e * (p e.2) ^ 2 := by
  simp only [cubeEnergy, affine_tgt_sub_affine_src, Nat.cast_one, one_pow, inv_one, one_mul]

end

end LatticeHC
