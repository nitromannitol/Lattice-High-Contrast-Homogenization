import LatticeHC.Support.TwoScale.DiscreteVsContinuum

/-!
# Bounds of the discrete solution

If `u ∈ C²` has `|u|, ‖∇u‖, ‖∇²u‖ ≤ K` and `|ū(x) − u(x/L)| ≤ ε` on `{0, …, L}^d`, then
`|ū| ≤ K + ε`, the first differences of `ū` are at most `K/L + 2ε` and the second differences at
most `K/L² + 4ε`, by the mean value inequalities of first and second order for `u`.
-/

open LatticeProb

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- First-order mean value inequality on `ℝ^d`: a differentiable function with `‖∇u‖ ≤ K` is
`K`-Lipschitz, `|u(z + v) − u(z)| ≤ K‖v‖`. -/
theorem abs_sub_le_of_norm_fderiv_le {u : Euc d → ℝ} (hu : Differentiable ℝ u) {K : ℝ}
    (hu1 : ∀ z, ‖fderiv ℝ u z‖ ≤ K) (z v : Euc d) : |u (z + v) - u z| ≤ K * ‖v‖ := by
  have h := (convex_univ (𝕜 := ℝ) (E := Euc d)).norm_image_sub_le_of_norm_fderiv_le
    (f := u) (C := K) (x := z) (y := z + v) (fun w _ => hu w) (fun w _ => hu1 w)
    (Set.mem_univ _) (Set.mem_univ _)
  rwa [Real.norm_eq_abs, add_sub_cancel_left] at h

/-- Second-order mean value inequality on `ℝ^d`: for `u ∈ C²` with `‖∇²u‖ ≤ K`, the mixed second
difference of step sizes `a` and `b` is at most `K‖a‖‖b‖`. -/
theorem abs_second_difference_le {u : Euc d → ℝ} (hu : ContDiff ℝ 2 u) {K : ℝ}
    (hu2 : ∀ z, ‖iteratedFDeriv ℝ 2 u z‖ ≤ K) (z a b : Euc d) :
    |u (z + b + a) - u (z + b) - u (z + a) + u z| ≤ K * ‖a‖ * ‖b‖ := by
  have hud : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hG : Differentiable ℝ (fderiv ℝ u) :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hGb : ∀ w, ‖fderiv ℝ (fderiv ℝ u) w‖ ≤ K := fun w => by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact hu2 w
  have hlip : ∀ w, ‖fderiv ℝ u (w + a) - fderiv ℝ u w‖ ≤ K * ‖a‖ := fun w => by
    have h := (convex_univ (𝕜 := ℝ) (E := Euc d)).norm_image_sub_le_of_norm_fderiv_le
      (f := fderiv ℝ u) (C := K) (x := w) (y := w + a) (fun w _ => hG w) (fun w _ => hGb w)
      (Set.mem_univ _) (Set.mem_univ _)
    rwa [add_sub_cancel_left] at h
  set g : Euc d → ℝ := fun w => u (w + a) - u w with hg
  have hgd : ∀ w, HasFDerivAt g (fderiv ℝ u (w + a) - fderiv ℝ u w) w := fun w =>
    ((hasFDerivAt_comp_add_right a).2 (hud (w + a)).hasFDerivAt).sub (hud w).hasFDerivAt
  have h := abs_sub_le_of_norm_fderiv_le (u := g) (K := K * ‖a‖)
    (fun w => (hgd w).differentiableAt) (fun w => by rw [(hgd w).fderiv]; exact hlip w) z b
  have e : g (z + b) - g z = u (z + b + a) - u (z + b) - u (z + a) + u z := by
    simp only [hg]
    ring
  rwa [e] at h

/-- **Bounds of the discrete solution**: if `u ∈ C²` with `|u|, ‖∇u‖, ‖∇²u‖ ≤ K` and
`|ū(x) − u(x/L)| ≤ ε` on `{0, …, L}^d`, then on the cube `|ū| ≤ K + ε`,
`|ū(x + e_i) − ū(x)| ≤ K/L + 2ε` and
`|ū(x + e_i + e_j) − ū(x + e_i) − ū(x + e_j) + ū(x)| ≤ K/L² + 4ε` (mean value inequalities of
first and second order for `u` at mesh `1/L`). -/
theorem discrete_solution_bounds (L : ℕ) (u : Euc d → ℝ) (hu : ContDiff ℝ 2 u)
    (K ε : ℝ) (hu0 : ∀ z, |u z| ≤ K) (hu1 : ∀ z, ‖fderiv ℝ u z‖ ≤ K)
    (hu2 : ∀ z, ‖iteratedFDeriv ℝ 2 u z‖ ≤ K) (ū : Site d → ℝ)
    (hū : ∀ x ∈ latticeCube (0 : Site d) L, |ū x - u ((L : ℝ)⁻¹ • toEuc x)| ≤ ε) :
    (∀ x ∈ latticeCube (0 : Site d) L, |ū x| ≤ K + ε) ∧
      (∀ (x : Site d) (i : Fin d), x ∈ latticeCube (0 : Site d) L →
        x + unit i ∈ latticeCube (0 : Site d) L → |ū (x + unit i) - ū x| ≤ K / L + 2 * ε) ∧
      ∀ (x : Site d) (i j : Fin d), x ∈ latticeCube (0 : Site d) L →
        x + unit i ∈ latticeCube (0 : Site d) L → x + unit j ∈ latticeCube (0 : Site d) L →
        x + unit i + unit j ∈ latticeCube (0 : Site d) L →
        |ū (x + unit i + unit j) - ū (x + unit i) - ū (x + unit j) + ū x| ≤
          K / (L : ℝ) ^ 2 + 4 * ε := by
  have hud : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hn : ∀ i : Fin d, ‖(L : ℝ)⁻¹ • (EuclideanSpace.single i (1 : ℝ) : Euc d)‖ = (L : ℝ)⁻¹ := by
    intro i
    rw [norm_smul]
    simp
  refine ⟨fun x hx => ?_, fun x i hx hxi => ?_, fun x i j hx hxi hxj hxij => ?_⟩
  · have h1 := hū x hx
    have h2 := hu0 ((L : ℝ)⁻¹ • toEuc x)
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith
  · have h1 := hū x hx
    have h2 := hū (x + unit i) hxi
    rw [inv_smul_toEuc_add_unit] at h2
    have h3 := abs_sub_le_of_norm_fderiv_le hud hu1 ((L : ℝ)⁻¹ • toEuc x)
      ((L : ℝ)⁻¹ • EuclideanSpace.single i (1 : ℝ))
    rw [hn, ← div_eq_mul_inv] at h3
    rw [abs_le] at h1 h2 h3 ⊢
    constructor <;> linarith
  · have h1 := hū x hx
    have h2 := hū (x + unit i) hxi
    have h3 := hū (x + unit j) hxj
    have h4 := hū (x + unit i + unit j) hxij
    rw [inv_smul_toEuc_add_unit] at h2 h3
    rw [inv_smul_toEuc_add_unit, inv_smul_toEuc_add_unit] at h4
    have h5 := abs_second_difference_le hu hu2 ((L : ℝ)⁻¹ • toEuc x)
      ((L : ℝ)⁻¹ • EuclideanSpace.single j (1 : ℝ)) ((L : ℝ)⁻¹ • EuclideanSpace.single i (1 : ℝ))
    rw [hn, hn] at h5
    have e : K / (L : ℝ) ^ 2 = K * (L : ℝ)⁻¹ * (L : ℝ)⁻¹ := by
      field_simp
    rw [e]
    rw [abs_le] at h1 h2 h3 h4 h5 ⊢
    constructor <;> linarith

end LatticeHC

end
