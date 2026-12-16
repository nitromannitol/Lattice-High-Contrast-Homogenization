import LatticeHC.Support.TwoScale.ContinuumC4

/-!
# Bounded derivatives of the sine series of the Dirichlet inverse

The Dirichlet inverse `u = (−DΔ_Q)⁻¹ f` of a test function and the sine series
`dirichletInverseSecond D f i` of `∂_i² u` have coefficients with every polynomial moment summable.
Consequently every iterated derivative of either function is bounded on all of `ℝ^d`, by the sum of
the termwise bounds. This qualitative boundedness is a hypothesis of the heat-semigroup proof of the
Hessian bound that replaces the interior Schauder estimate; no quantitative information is used.
-/

open MeasureTheory LatticeProb

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- Every iterated derivative of the Dirichlet inverse of a test function is bounded on `ℝ^d`. -/
theorem exists_bound_iteratedFDeriv_dirichletInverse (hd : 1 ≤ d) {D : ℝ} (hD : 0 < D)
    (f : Euc d → ℝ) (hf : Sobolev.IsTestFn (unitCube d) f) (j : ℕ) :
    ∃ M : ℝ, ∀ x : Euc d, ‖iteratedFDeriv ℝ j (dirichletInverse D f) x‖ ≤ M := by
  have hv : Summable fun k : Fin d → ℕ => Real.sqrt 2 ^ d * d ^ j *
      (dirichletEigenvalue k ^ j * |(D * dirichletEigenvalue k)⁻¹ * sineCoeff f k|) :=
    (summable_pow_mul_abs_inverseCoeff hd hD f hf j).mul_left _
  obtain ⟨M, hM⟩ := hv
  refine ⟨M, fun x => ?_⟩
  rw [iteratedFDeriv_dirichletInverse hd hD f hf j x]
  exact tsum_of_norm_bounded hM fun k => norm_iteratedFDeriv_inverseTerm_le _ k j x

/-- Every iterated derivative of the sine series `∂_i² u` of the Dirichlet inverse
`u = (−DΔ_Q)⁻¹ f` is bounded on `ℝ^d`. -/
theorem exists_bound_iteratedFDeriv_dirichletInverseSecond (hd : 1 ≤ d) {D : ℝ} (hD : 0 < D)
    (f : Euc d → ℝ) (hf : Sobolev.IsTestFn (unitCube d) f) (i : Fin d) (j : ℕ) :
    ∃ M : ℝ, ∀ x : Euc d, ‖iteratedFDeriv ℝ j (dirichletInverseSecond D f i) x‖ ≤ M := by
  have hs := summable_pow_mul_abs_dirichletInverseSecond hd hD f hf i
  have hv : Summable fun k : Fin d → ℕ => Real.sqrt 2 ^ d * d ^ j *
      (dirichletEigenvalue k ^ j *
        |-(sineFreqSq i k * ((D * dirichletEigenvalue k)⁻¹ * sineCoeff f k))|) :=
    (hs j).mul_left _
  obtain ⟨M, hM⟩ := hv
  refine ⟨M, fun x => ?_⟩
  have h : dirichletInverseSecond D f i = sineSeries fun k =>
      -(sineFreqSq i k * ((D * dirichletEigenvalue k)⁻¹ * sineCoeff f k)) := rfl
  rw [h, iteratedFDeriv_sineSeries hs j x]
  exact tsum_of_norm_bounded hM fun k => norm_iteratedFDeriv_inverseTerm_le _ k j x

end LatticeHC
