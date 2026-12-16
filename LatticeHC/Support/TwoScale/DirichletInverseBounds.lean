import LatticeHC.Support.TwoScale.ContinuumC2
import LatticeHC.Support.TwoScale.ContinuumC4

/-!
# The bounds on the Dirichlet inverse used by the two-scale expansion

The two-scale expansion consumes exactly two estimates on `u = (−DΔ_Q)⁻¹ f`: the sup, gradient and
Hessian bound, and the bound on the pure fourth derivatives. `DirichletInverseBounds d` is the
conjunction of these two estimates, and the interior Schauder estimate implies it.
-/

open MeasureTheory LatticeProb

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- The two bounds on the Dirichlet inverse that the two-scale expansion consumes: the sup, gradient
and Hessian bound, and the bound on the pure fourth derivatives. -/
def DirichletInverseBounds (d : ℕ) : Prop :=
  (∃ C : ℝ, 0 ≤ C ∧ ∀ (D : ℝ), 0 < D → ∀ f : Euc d → ℝ, Sobolev.IsTestFn (unitCube d) f →
      ∀ z : Euc d, |dirichletInverse D f z| ≤ C * c3Norm f / D ∧
        ‖fderiv ℝ (dirichletInverse D f) z‖ ≤ C * c3Norm f / D ∧
        ‖iteratedFDeriv ℝ 2 (dirichletInverse D f) z‖ ≤ C * c3Norm f / D) ∧
  (∃ C : ℝ, 0 ≤ C ∧ ∀ (D : ℝ), 0 < D → ∀ f : Euc d → ℝ, Sobolev.IsTestFn (unitCube d) f →
      ∀ (z : Euc d) (i : Fin d), |iteratedFDeriv ℝ 4 (dirichletInverse D f) z
        ![EuclideanSpace.single i 1, EuclideanSpace.single i 1, EuclideanSpace.single i 1,
          EuclideanSpace.single i 1]| ≤ C * c3Norm f / D)

/-- The interior Schauder estimate gives the two bounds. -/
theorem dirichletInverseBounds_of_schauder (hd : 1 ≤ d)
    (hSch : LatticeHC.External.SchauderInterior d) : DirichletInverseBounds d :=
  ⟨exists_norm_iteratedFDeriv_dirichletInverse_le_two hd hSch,
    exists_abs_fourth_deriv_dirichletInverse_le hd hSch⟩

end LatticeHC

end
