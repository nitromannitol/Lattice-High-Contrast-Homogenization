import LatticeHC.Support.AppendixA.CoarseDefs
import LatticeHC.Support.Lattice.Membership

/-!
# The Dirichlet problem of `A_□` has no freedom when every vertex is a boundary vertex

The coarse-grained matrix `A_□` of the lattice cube `□ = z + {0, …, L}^d` is characterized by
`p · A_□ p = min { ℰ_□(u) : u = p · x on the vertex boundary of □ }`. When every vertex of `□` is a
boundary vertex, the boundary condition pins down `u` on all of `□`, and `ℰ_□(u)` only reads the
values of `u` on `□` (both endpoints of an edge of `□` lie in `□`). So the set over which the
minimum is taken is the single energy `ℰ_□(p · x)`, and
`p · A_□ p = ℰ_□(p · x)`.
* If the vertex boundary is the whole cube, the minimum is the energy of the affine function; the
  fact that `ℰ_□(u)` depends only on the values of `u` on `□` is `cubeEnergy_congr`.
-/

namespace LatticeHC

open LatticeProb Matrix

variable {d : ℕ}

noncomputable section

/-- On a cube all of whose vertices are boundary vertices, the Dirichlet problem has no freedom:
the quadratic form of `A_□` is the energy of the affine function. -/
theorem dotProduct_coarseA_of_vertexBoundary_eq (c : Edge d → ℝ) (z : Site d) (L : ℕ)
    (hc : ∀ e ∈ edgesOf z L, 0 < c e) (hvb : vertexBoundary z L = latticeCube z L)
    (p : Fin d → ℝ) :
    p ⬝ᵥ (coarseA c z L hc *ᵥ p) = cubeEnergy c z L (affine p) := by
  have hset : {E | ∃ u : Site d → ℝ, (∀ x ∈ vertexBoundary z L, u x = affine p x) ∧
      E = cubeEnergy c z L u} = {cubeEnergy c z L (affine p)} := by
    ext E
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact cubeEnergy_congr fun x hx => hu x (hvb ▸ hx)
    · rintro rfl
      exact ⟨affine p, fun x _ => rfl, rfl⟩
  have hleast := (coarseA_spec c z L hc).2 p
  rw [hset] at hleast
  exact hleast.1

end

end LatticeHC
