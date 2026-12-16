import LatticeHC.Support.TwoScale.ContinuumC4
import LatticeHC.Support.Heat.HessianBound
import LatticeHC.Support.Heat.SineSeriesBounded

/-!
# Pure fourth derivatives of the Dirichlet inverse without the Schauder estimate

For `u = (−DΔ_Q)⁻¹ f` the function `w = ∂_i²u` is a smooth sine series with bounded derivatives of
every order, `|w| ≤ c3Norm f/(8D)`, and `Δw = −∂_i² sineSum f / D` is `c3Norm f / D`-Lipschitz since
`‖∇³ sineSum f‖ ≤ c3Norm f`. The heat-semigroup Hessian bound
`exists_norm_iteratedFDeriv_two_le_of_bounded` then bounds `‖∇²w‖`, whose `(e_i, e_i)` entry is
`∂_i⁴u`; this replaces the interior Schauder estimate (GT01, Theorem 4.6) used in
`exists_abs_fourth_deriv_dirichletInverse_le`.
-/

open MeasureTheory LatticeProb

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- The gradient of the Laplacian of `∂_i² u` is bounded by `c3Norm f / D` on `ℝ^d`:
`Δ(∂_i² u) = −∂_i² sineSum f / D` and `∂_i² sineSum f` is `c3Norm f`-Lipschitz. -/
theorem norm_fderiv_laplacianSum_dirichletInverseSecond_le (hd : 1 ≤ d) {D : ℝ} (hD : 0 < D)
    (f : Euc d → ℝ) (hf : Sobolev.IsTestFn (unitCube d) f) (i : Fin d) (y : Euc d) :
    ‖fderiv ℝ (laplacianSum (dirichletInverseSecond D f i)) y‖ ≤ c3Norm f / D := by
  have he1 : ‖(EuclideanSpace.single i 1 : Euc d)‖ ≤ 1 := by simp
  have hc : 0 ≤ c3Norm f := (abs_nonneg _).trans (abs_le_c3Norm hf 0)
  have hcD : 0 ≤ c3Norm f / D := div_nonneg hc hD.le
  have hfun : laplacianSum (dirichletInverseSecond D f i) = fun x =>
      -(iteratedFDeriv ℝ 2 (sineSum f) x
        ![EuclideanSpace.single i 1, EuclideanSpace.single i 1]) / D :=
    funext (laplacianSum_dirichletInverseSecond hd hD f hf i)
  have hlip : LipschitzWith (c3Norm f / D).toNNReal
      (laplacianSum (dirichletInverseSecond D f i)) := by
    refine LipschitzWith.of_dist_le_mul fun x z => ?_
    rw [hfun, Real.coe_toNNReal _ hcD, Real.dist_eq]
    have e : -(iteratedFDeriv ℝ 2 (sineSum f) x
            ![EuclideanSpace.single i 1, EuclideanSpace.single i 1]) / D -
        -(iteratedFDeriv ℝ 2 (sineSum f) z
            ![EuclideanSpace.single i 1, EuclideanSpace.single i 1]) / D =
        (iteratedFDeriv ℝ 2 (sineSum f) z
            ![EuclideanSpace.single i 1, EuclideanSpace.single i 1] -
          iteratedFDeriv ℝ 2 (sineSum f) x
            ![EuclideanSpace.single i 1, EuclideanSpace.single i 1]) / D := by
      ring
    rw [e, abs_div, abs_of_pos hD]
    have h1 := abs_iteratedFDeriv_two_sineSum_apply_sub_le hd f hf he1 z x
    rw [dist_comm z x] at h1
    calc |iteratedFDeriv ℝ 2 (sineSum f) z
            ![EuclideanSpace.single i 1, EuclideanSpace.single i 1] -
          iteratedFDeriv ℝ 2 (sineSum f) x
            ![EuclideanSpace.single i 1, EuclideanSpace.single i 1]| / D
        ≤ c3Norm f * dist x z / D := div_le_div_of_nonneg_right h1 hD.le
      _ = c3Norm f / D * dist x z := by ring
  have h := norm_fderiv_le_of_lipschitz ℝ (x₀ := y) hlip
  rwa [Real.coe_toNNReal _ hcD] at h

/-- `exists_abs_fourth_deriv_dirichletInverse_le` without the Schauder hypothesis: the
heat-semigroup Hessian bound applied to `w = ∂_i² u`. -/
theorem exists_abs_fourth_deriv_dirichletInverse_le_free (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (D : ℝ), 0 < D → ∀ f : Euc d → ℝ, Sobolev.IsTestFn (unitCube d) f →
      ∀ (z : Euc d) (i : Fin d), |iteratedFDeriv ℝ 4 (dirichletInverse D f) z
        ![EuclideanSpace.single i 1, EuclideanSpace.single i 1, EuclideanSpace.single i 1,
          EuclideanSpace.single i 1]| ≤ C * c3Norm f / D := by
  obtain ⟨K, hK, hKb⟩ := exists_norm_iteratedFDeriv_two_le_of_bounded (d := d)
  refine ⟨9 * K / 8, by positivity, fun D hD f hf z i => ?_⟩
  have he1 : ‖(EuclideanSpace.single i 1 : Euc d)‖ ≤ 1 := by simp
  have hbd : BoundedDerivs 4 (dirichletInverseSecond D f i) :=
    ⟨contDiff_sineSeries_nat (summable_pow_mul_abs_dirichletInverseSecond hd hD f hf i) 4,
      fun k _ => exists_bound_iteratedFDeriv_dirichletInverseSecond hd hD f hf i k⟩
  have hsch := hKb (dirichletInverseSecond D f i) (c3Norm f / D / 8) (c3Norm f / D) hbd
    (fun x => abs_dirichletInverseSecond_le hd hD f hf i x)
    (fun x => norm_fderiv_laplacianSum_dirichletInverseSecond_le hd hD f hf i x) z
  rw [iteratedFDeriv_four_dirichletInverse_eq hd hD f hf i z]
  calc |iteratedFDeriv ℝ 2 (dirichletInverseSecond D f i) z
        ![EuclideanSpace.single i 1, EuclideanSpace.single i 1]|
      ≤ ‖iteratedFDeriv ℝ 2 (dirichletInverseSecond D f i) z‖ :=
        abs_apply_self_le_norm _ he1
    _ ≤ K * (c3Norm f / D / 8 + c3Norm f / D) := hsch
    _ = 9 * K / 8 * c3Norm f / D := by ring

end LatticeHC

end
