import LatticeHC.Support.Guards.CoarseDirichletSingleton
import LatticeHC.Support.Guards.UnitCubeBoundary
import LatticeHC.Support.Guards.UnitCubeEnergy

/-!
# The diagonal of the side-one coarse-grained matrix

On a cube `□ = z + {0, 1}^d` of side one every vertex is a boundary vertex, so the Dirichlet
problem of `A_□` has no freedom and the quadratic form of `A_□` is the energy of the affine
function (`dotProduct_coarseA_of_vertexBoundary_eq`). The gradient of the affine function with
slope `e_j` is the indicator of the direction `j`, so the diagonal entry `(A_□)_{jj}` is the
face-weighted sum of the conductances of the edges of `□` in direction `j`:
`Σ_{e ∈ □, e.dir = j} w_□(e) c_e`.
-/

namespace LatticeHC

open LatticeProb Matrix

variable {d : ℕ}

noncomputable section

/-- The diagonal of the side-one coarse-grained matrix is the face-weighted sum of the
conductances of the edges of the cube in that direction. -/
theorem coarseA_one_apply_self (c : Edge d → ℝ) (z : Site d)
    (hc : ∀ e ∈ edgesOf z 1, 0 < c e) (hd : 0 < d) (j : Fin d) :
    coarseA c z 1 hc j j =
      ∑ e ∈ (edgesOf z 1).filter (fun e => e.2 = j), faceWeight z 1 e * c e := by
  let p : Fin d → ℝ := Pi.single j 1
  have h := dotProduct_coarseA_of_vertexBoundary_eq c z 1 hc (vertexBoundary_one hd z) p
  rw [cubeEnergy_one_affine] at h
  have hL : p ⬝ᵥ (coarseA c z 1 hc *ᵥ p) =
      coarseA c z 1 hc j j := by
    simp [p, dotProduct, mulVec, Pi.single_apply]
  have hR : (∑ e ∈ edgesOf z 1, faceWeight z 1 e * c e * (p e.2) ^ 2) =
      ∑ e ∈ (edgesOf z 1).filter (fun e => e.2 = j), faceWeight z 1 e * c e := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases he : e.2 = j <;> simp [p, he]
  rw [hL, hR] at h
  exact h

end

end LatticeHC
