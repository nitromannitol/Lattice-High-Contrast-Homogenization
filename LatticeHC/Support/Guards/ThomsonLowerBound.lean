import LatticeHC.Support.TwoScale.PrimalDual

/-!
# Thomson's principle for conductances bounded below

When the conductances are bounded below by `lam > 0`, the Thomson energy `Σ_e J_e²/c_e` of a flow is
at most `lam⁻¹` times its unweighted energy `Σ_e J_e²`. This strips the conductance out of the
bound of `sum_mul_dirichletGreen_le_thomson`, which is what lets a uniformly bounded field satisfy
the Green-function clause of (H3) with no probabilistic input at all.

* `sum_mul_dirichletGreen_le_inv_mul`: the Dirichlet Green form of `g` is at most `lam⁻¹` times the
  unweighted energy of any flow with divergence `g` on `U`.
* `sum_sq_le_of_abs_le`: the unweighted energy of a flow, in terms of a pointwise majorant of its
  absolute value.
-/

namespace LatticeHC

open LatticeProb

variable {d : ℕ}

noncomputable section

/-- **Thomson's principle for conductances bounded below**: for `c ≥ lam > 0` and a flow `J` whose
divergence is `g` on `U`, the Dirichlet Green form of `g` is at most `lam⁻¹` times the unweighted
energy of `J`. -/
theorem sum_mul_dirichletGreen_le_inv_mul (hd : 1 ≤ d) (c : Edge d → ℝ) (hc : ∀ e, 0 < c e)
    {lam : ℝ} (hlam : 0 < lam) (hcl : ∀ e : Edge d, lam ≤ c e)
    (U S : Finset (Site d)) (g : Site d → ℝ) (J : Edge d → ℝ)
    (hJ : ∀ x ∈ U, ∑ j : Fin d, (J (x - unit j, j) - J (x, j)) = g x)
    (hS : ∀ x (j : Fin d), (x ∈ U ∨ x + unit j ∈ U) → x ∈ S) :
    ∑ x ∈ U, g x * (∑ z ∈ U, dirichletGreen c U x z * g z) ≤
      lam⁻¹ * ∑ x ∈ S, ∑ j : Fin d, J (x, j) ^ 2 := by
  refine le_trans (sum_mul_dirichletGreen_le_thomson hd c hc U S g J hJ hS) ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← div_eq_inv_mul]
  exact div_le_div_of_nonneg_left (sq_nonneg _) hlam (hcl (x, j))

/-- The unweighted energy of a flow in terms of a pointwise majorant of its square. -/
theorem sum_sq_le_of_abs_le (S : Finset (Site d)) (J : Edge d → ℝ) (K : Edge d → ℝ)
    (hK : ∀ e : Edge d, |J e| ≤ K e) :
    ∑ x ∈ S, ∑ j : Fin d, J (x, j) ^ 2 ≤ ∑ x ∈ S, ∑ j : Fin d, K (x, j) ^ 2 := by
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun j _ => ?_
  have h := hK (x, j)
  calc J (x, j) ^ 2 = |J (x, j)| ^ 2 := (sq_abs _).symm
    _ ≤ K (x, j) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2

end

end LatticeHC
