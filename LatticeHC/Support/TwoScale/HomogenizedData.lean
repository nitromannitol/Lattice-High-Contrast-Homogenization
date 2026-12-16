import LatticeHC.Support.TwoScale.ContinuumC4
import LatticeHC.Support.TwoScale.DiscreteBounds
import LatticeHC.Support.TwoScale.DiscreteSolution
import LatticeHC.Support.TwoScale.RiemannSum

/-!
# The homogenized discrete solution

Steps 2 and 4 of the proof of `e:general-dirichlet` and `e:general-bracket`: the discrete
solution `ū` of the homogenized problem with source `f(·/L)` is
within `C‖f‖_{C³}/(D L²)` of `u(·/L)`, its values, gradients and second differences are bounded by
`C‖f‖_{C³}/D` times `1`, `L⁻¹`, `L⁻²`, and `|⟨f(·/L), ū⟩_L − ∫_Q f u| ≤ C‖f‖²_{C³}/(D L)`.
-/

open LatticeProb MeasureTheory

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- The product of a test function `f` and a `C¹` function `u` with `|u|, ‖∇u‖ ≤ M` is
`2 c3Norm f * M`-Lipschitz on `ℝ^d`. -/
theorem abs_mul_sub_mul_le_of_norm_fderiv_le {f u : Euc d → ℝ}
    (hf : Sobolev.IsTestFn (unitCube d) f) (hu : ContDiff ℝ 1 u) {M : ℝ}
    (hu0 : ∀ z, |u z| ≤ M) (hu1 : ∀ z, ‖fderiv ℝ u z‖ ≤ M) (y z : Euc d) :
    |f y * u y - f z * u z| ≤ 2 * c3Norm f * M * dist y z := by
  have hf1 : ContDiff ℝ 1 f := hf.1.of_le (by exact_mod_cast le_top)
  have hfd : Differentiable ℝ f := hf1.differentiable (by norm_num)
  have hud : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hc : 0 ≤ c3Norm f := (abs_nonneg _).trans (abs_le_c3Norm hf 0)
  have hM : 0 ≤ M := (abs_nonneg _).trans (hu0 0)
  have hg : ∀ w, ‖fderiv ℝ (fun v => f v * u v) w‖ ≤ 2 * c3Norm f * M := fun w => by
    rw [fderiv_fun_mul (hfd w) (hud w)]
    have h1 : ‖fderiv ℝ f w‖ ≤ c3Norm f := by
      have := norm_iteratedFDeriv_le_c3Norm hf (m := 1) (by norm_num) w
      rwa [norm_iteratedFDeriv_one] at this
    have h2 := abs_le_c3Norm hf w
    calc ‖f w • fderiv ℝ u w + u w • fderiv ℝ f w‖
        ≤ ‖f w • fderiv ℝ u w‖ + ‖u w • fderiv ℝ f w‖ := norm_add_le _ _
      _ = |f w| * ‖fderiv ℝ u w‖ + |u w| * ‖fderiv ℝ f w‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ c3Norm f * M + M * c3Norm f := by
        gcongr
        · exact hu1 w
        · exact hu0 w
      _ = 2 * c3Norm f * M := by ring
  have h := abs_sub_le_of_norm_fderiv_le (u := fun v => f v * u v)
    (hfd.mul hud) hg z (y - z)
  rwa [add_sub_cancel, ← dist_eq_norm] at h

/-- **The Riemann sum of a test function times a `C¹` function**: if `|u|, ‖∇u‖ ≤ M`, the
normalized sum of `(f u)(x/L)` over the open box is within `3 d c3Norm f * M / L` of `∫_Q f u`. -/
theorem abs_riemann_sum_mul_sub_integral_le (hd : 1 ≤ d) (L : ℕ) (hL : 1 ≤ L) {f u : Euc d → ℝ}
    (hf : Sobolev.IsTestFn (unitCube d) f) (hu : ContDiff ℝ 1 u) {M : ℝ}
    (hu0 : ∀ z, |u z| ≤ M) (hu1 : ∀ z, ‖fderiv ℝ u z‖ ≤ M) :
    |((L : ℝ) ^ d)⁻¹ * ∑ x ∈ openBox d L, f ((L : ℝ)⁻¹ • toEuc x) * u ((L : ℝ)⁻¹ • toEuc x) -
        ∫ z in unitCube d, f z * u z| ≤ 3 * d * c3Norm f * M / L := by
  have h := abs_riemann_sum_sub_integral_le hd L hL (fun z => f z * u z)
    (2 * c3Norm f * M) (c3Norm f * M)
    (abs_mul_sub_mul_le_of_norm_fderiv_le hf hu hu0 hu1) (fun z => by
      rw [abs_mul]
      exact mul_le_mul (abs_le_c3Norm hf z) (hu0 z) (abs_nonneg _)
        ((abs_nonneg _).trans (abs_le_c3Norm hf 0)))
  refine h.trans (le_of_eq ?_)
  ring

/-- Replacing the discrete solution `ū` by `u(·/L)` in the `L^{-d}`-weighted sum of `f(x/L) ū`
over the open box costs at most `c3Norm f * ε` when `|ū(x) − u(x/L)| ≤ ε` there. -/
theorem abs_weighted_sum_sub_le (L : ℕ) (hL : 1 ≤ L) {f u : Euc d → ℝ}
    (hf : Sobolev.IsTestFn (unitCube d) f) (ū : Site d → ℝ) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ x ∈ openBox d L, |ū x - u ((L : ℝ)⁻¹ • toEuc x)| ≤ ε) :
    |((L : ℝ) ^ d)⁻¹ * ∑ x ∈ openBox d L, f ((L : ℝ)⁻¹ • toEuc x) * ū x -
        ((L : ℝ) ^ d)⁻¹ * ∑ x ∈ openBox d L, f ((L : ℝ)⁻¹ • toEuc x) * u ((L : ℝ)⁻¹ • toEuc x)| ≤
      c3Norm f * ε := by
  have hc : 0 ≤ c3Norm f := (abs_nonneg _).trans (abs_le_c3Norm hf 0)
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hLd : (0 : ℝ) ≤ ((L : ℝ) ^ d)⁻¹ := by positivity
  have hcard : ((openBox d L).card : ℝ) ≤ (L : ℝ) ^ d := by
    rw [card_openBox_eq_pred_pow]
    exact_mod_cast Nat.pow_le_pow_left (Nat.sub_le L 1) d
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg hLd]
  have hsum : |∑ x ∈ openBox d L, (f ((L : ℝ)⁻¹ • toEuc x) * ū x -
      f ((L : ℝ)⁻¹ • toEuc x) * u ((L : ℝ)⁻¹ • toEuc x))| ≤
      ∑ _x ∈ openBox d L, c3Norm f * ε := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x hx => ?_)
    rw [← mul_sub, abs_mul]
    exact mul_le_mul (abs_le_c3Norm hf _) (hε x hx) (abs_nonneg _) hc
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  calc ((L : ℝ) ^ d)⁻¹ * |∑ x ∈ openBox d L, (f ((L : ℝ)⁻¹ • toEuc x) * ū x -
        f ((L : ℝ)⁻¹ • toEuc x) * u ((L : ℝ)⁻¹ • toEuc x))|
      ≤ ((L : ℝ) ^ d)⁻¹ * ((openBox d L).card * (c3Norm f * ε)) :=
        mul_le_mul_of_nonneg_left hsum hLd
    _ ≤ ((L : ℝ) ^ d)⁻¹ * ((L : ℝ) ^ d * (c3Norm f * ε)) := by
        gcongr
    _ = c3Norm f * ε := by
        have : (L : ℝ) ^ d ≠ 0 := by positivity
        field_simp

/-- **The pairing of a test function with the discrete solution**: if `|ū(x) − u(x/L)| ≤ ε` on the
open box and `|u|, ‖∇u‖ ≤ M`, then `L^{-d} Σ f(x/L) ū(x)` is within
`c3Norm f * ε + 3 d c3Norm f * M / L` of `∫_Q f u` (`abs_weighted_sum_sub_le` and
`abs_riemann_sum_mul_sub_integral_le`). -/
private theorem abs_weighted_sum_sub_integral_le (hd : 1 ≤ d) (L : ℕ) (hL : 1 ≤ L)
    {f u : Euc d → ℝ} (hf : Sobolev.IsTestFn (unitCube d) f) (hu : ContDiff ℝ 1 u) {M : ℝ}
    (hu0 : ∀ z, |u z| ≤ M) (hu1 : ∀ z, ‖fderiv ℝ u z‖ ≤ M) (ū : Site d → ℝ) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε : ∀ x ∈ openBox d L, |ū x - u ((L : ℝ)⁻¹ • toEuc x)| ≤ ε) :
    |((L : ℝ) ^ d)⁻¹ * ∑ x ∈ openBox d L, f ((L : ℝ)⁻¹ • toEuc x) * ū x -
        ∫ z in unitCube d, f z * u z| ≤ c3Norm f * ε + 3 * d * c3Norm f * M / L := by
  have hA := abs_riemann_sum_mul_sub_integral_le hd L hL hf hu hu0 hu1
  have hB := abs_weighted_sum_sub_le L hL hf ū (u := u) hε0 hε
  refine (abs_sub_le _ (((L : ℝ) ^ d)⁻¹ * ∑ x ∈ openBox d L,
    f ((L : ℝ)⁻¹ • toEuc x) * u ((L : ℝ)⁻¹ • toEuc x)) _).trans ?_
  exact add_le_add hB hA

/-- The constants of the pairing bound: with `t = c / D` and `X = d C₄ t / 96`, for `L ≥ 1`,
`c X / L² + 3 d c (C₂ c / D) / L ≤ (C₂ + 3 d C₂ + d C₄) c² / (D L)`. -/
private theorem pairing_error_add_le_const_mul_div {C₂ C₄ c D L : ℝ} (hC₂ : 0 ≤ C₂) (hC₄ : 0 ≤ C₄)
    (hc : 0 ≤ c) (hD : 0 < D) (hL : 1 ≤ L) :
    c * ((d * C₄ * (c / D) / 96) / L ^ 2) + 3 * d * c * (C₂ * c / D) / L ≤
      (C₂ + 3 * d * C₂ + d * C₄) * c ^ 2 / (D * L) := by
  have hL0 : 0 < L := by linarith
  have hLL : L ≤ L ^ 2 := by nlinarith
  have ht0 : 0 ≤ c / D := div_nonneg hc hD.le
  set t := c / D with ht
  set X := (d : ℝ) * C₄ * t / 96 with hXdef
  have hX : 0 ≤ X := by positivity
  have hXL : X / L ^ 2 ≤ X / L := by gcongr
  have p1 : 0 ≤ C₂ * t := by positivity
  have p2 : 0 ≤ (d : ℝ) * C₂ * t := by positivity
  have p3 : 0 ≤ (d : ℝ) * C₄ * t := by positivity
  have e5 : (C₂ + 3 * d * C₂ + d * C₄) * c ^ 2 / (D * L) =
      (C₂ + 3 * d * C₂ + d * C₄) * c * t / L := by
    rw [ht]
    field_simp
  have e6 : 3 * (d : ℝ) * c * (C₂ * c / D) / L = 3 * d * C₂ * c * t / L := by
    rw [ht]
    field_simp
  have h7 : c * (X / L ^ 2) ≤ c * X / L := by
    calc c * (X / L ^ 2) ≤ c * (X / L) := mul_le_mul_of_nonneg_left hXL hc
      _ = c * X / L := by ring
  rw [e5, e6]
  calc c * (X / L ^ 2) + 3 * d * C₂ * c * t / L
      ≤ c * X / L + 3 * d * C₂ * c * t / L := by linarith [h7]
    _ = (c * X + 3 * d * C₂ * c * t) / L := by ring
    _ ≤ (C₂ + 3 * d * C₂ + d * C₄) * c * t / L := by
      gcongr
      rw [hXdef]
      nlinarith [mul_nonneg p1 hc, mul_nonneg p2 hc, mul_nonneg p3 hc]

/-- **The homogenized discrete solution** (Steps 2 and 4 of the proof of `e:general-dirichlet` and
`e:general-bracket`): there is `C(d)` such
that, for `D > 0`, a test function `f`, `L ≥ 1`, and `ū` vanishing outside the box and solving
`L² D Σ_i (2ū − ū(· + e_i) − ū(· − e_i)) = f(·/L)` in it, with `u = (−DΔ_Q)⁻¹ f`:
`|ū − u(·/L)| ≤ C‖f‖_{C³}/(D L²)` on the cube, `|ū| ≤ C‖f‖_{C³}/D`,
`|∇ū| ≤ (C‖f‖_{C³}/D)/L` on the cube edges, the second differences are at most
`(C‖f‖_{C³}/D)/L²`, and `|⟨f(·/L), ū⟩_L − ∫_Q f u| ≤ C‖f‖²_{C³}/(D L)` (the interior bounds of `u`,
`abs_discrete_sub_continuum_le`, `discrete_solution_bounds`, and the Riemann sum of `f u`). -/
theorem exists_homogenized_discrete_bounds (hd : 3 ≤ d)
    (hSch : LatticeHC.External.SchauderInterior d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (D : ℝ), 0 < D → ∀ f : Euc d → ℝ, Sobolev.IsTestFn (unitCube d) f →
      ∀ (L : ℕ), 1 ≤ L → ∀ ū : Site d → ℝ, (∀ x, x ∉ openBox d L → ū x = 0) →
      (∀ x ∈ openBox d L, (L : ℝ) ^ 2 * D * ∑ i, (2 * ū x - ū (x + unit i) - ū (x - unit i)) =
        f ((L : ℝ)⁻¹ • toEuc x)) →
      (∀ x ∈ latticeCube (0 : Site d) L,
        |ū x - dirichletInverse D f ((L : ℝ)⁻¹ • toEuc x)| ≤ C * c3Norm f / (D * (L : ℝ) ^ 2)) ∧
      (∀ x, |ū x| ≤ C * c3Norm f / D) ∧
      (∀ e ∈ edgesOf (0 : Site d) L, |ū e.tgt - ū e.src| ≤ C * c3Norm f / D / L) ∧
      (∀ (x : Site d) (i j : Fin d), x ∈ latticeCube (0 : Site d) L →
        x + unit i ∈ latticeCube (0 : Site d) L → x + unit j ∈ latticeCube (0 : Site d) L →
        x + unit i + unit j ∈ latticeCube (0 : Site d) L →
        |ū (x + unit i + unit j) - ū (x + unit i) - ū (x + unit j) + ū x| ≤
          C * c3Norm f / D / (L : ℝ) ^ 2) ∧
      |((L : ℝ) ^ d)⁻¹ * ∑ x ∈ openBox d L, f ((L : ℝ)⁻¹ • toEuc x) * ū x - dirichletForm D f| ≤
        C * c3Norm f ^ 2 / (D * L) := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨C₂, hC₂, h2⟩ := exists_norm_iteratedFDeriv_dirichletInverse_le_two hd1 hSch
  obtain ⟨C₄, hC₄, h4⟩ := exists_abs_fourth_deriv_dirichletInverse_le hd1 hSch
  refine ⟨C₂ + 3 * d * C₂ + d * C₄, by positivity, ?_⟩
  intro D hD f hf L hL ū hū0 hū
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hLL : (L : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith
  have hc : 0 ≤ c3Norm f := (abs_nonneg _).trans (abs_le_c3Norm hf 0)
  obtain ⟨hsmooth, hΔ, hu0, hform⟩ := dirichletInverse_spec hd1 D hD f hf
  set u := dirichletInverse D f with hu
  set c := c3Norm f with hcdef
  set t := c / D with ht
  have ht0 : 0 ≤ t := div_nonneg hc hD.le
  have e1 : ∀ a : ℝ, a * c / D = a * t := fun a => by rw [ht, mul_div_assoc]
  have hbd : ∀ x ∈ vertexBoundary (0 : Site d) L, ū x = 0 := fun x hx => hū0 x fun h =>
    ((mem_openBox_iff_mem_latticeCube_not_mem_vertexBoundary L x).1 h).2 hx
  have hint : ∀ x ∈ latticeCube (0 : Site d) L, x ∉ vertexBoundary 0 L →
      (L : ℝ) ^ 2 * D * ∑ i, (2 * ū x - ū (x + unit i) - ū (x - unit i)) =
        f ((L : ℝ)⁻¹ • toEuc x) := fun x hx hxb =>
    hū x ((mem_openBox_iff_mem_latticeCube_not_mem_vertexBoundary L x).2 ⟨hx, hxb⟩)
  have key := abs_discrete_sub_continuum_le hd1 L hL D hD f u (hsmooth 4) (C₄ * c / D)
    (fun y i => h4 D hD f hf y i) hΔ hu0 ū hbd hint
  have hX : 0 ≤ d * C₄ * t / 96 := by positivity
  have hε : (d : ℝ) * (C₄ * c / D) / (96 * (L : ℝ) ^ 2) = (d * C₄ * t / 96) / (L : ℝ) ^ 2 := by
    rw [e1]
    field_simp
  rw [hε] at key
  set X := (d : ℝ) * C₄ * t / 96 with hXdef
  have hXL : X / (L : ℝ) ^ 2 ≤ X / L := by gcongr
  have p1 : 0 ≤ C₂ * t := by positivity
  have p2 : 0 ≤ (d : ℝ) * C₂ * t := by positivity
  have p3 : 0 ≤ (d : ℝ) * C₄ * t := by positivity
  have hb := discrete_solution_bounds L u (hsmooth 2) (C₂ * c / D) (X / (L : ℝ) ^ 2)
    (fun z => (h2 D hD f hf z).1) (fun z => (h2 D hD f hf z).2.1)
    (fun z => (h2 D hD f hf z).2.2) ū key
  have e2 : ∀ a : ℝ, a * c / (D * (L : ℝ) ^ 2) = a * t / (L : ℝ) ^ 2 := fun a => by
    rw [ht]
    field_simp
  have e3 : ∀ a : ℝ, a * c / D / L = a * t / L := fun a => by rw [e1]
  have e4 : ∀ a : ℝ, a * c / D / (L : ℝ) ^ 2 = a * t / (L : ℝ) ^ 2 := fun a => by rw [e1]
  have hXd : X / L ≤ X := div_le_self hX hL1
  have hmemBox : ∀ x ∈ openBox d L, x ∈ latticeCube (0 : Site d) L := fun x hx =>
    ((mem_openBox_iff_mem_latticeCube_not_mem_vertexBoundary L x).1 hx).1
  refine ⟨fun x hx => ?_, fun x => ?_, ?_, ?_, ?_⟩
  · refine (key x hx).trans ?_
    rw [e2]
    gcongr
    linarith [hXdef]
  · by_cases hx : x ∈ latticeCube (0 : Site d) L
    · refine (hb.1 x hx).trans ?_
      rw [e1, e1]
      linarith [hXL, hXd, hXdef]
    · rw [hū0 x fun h => hx (hmemBox x h), abs_zero]
      positivity
  · rintro ⟨x, j⟩ he
    simp only [edgesOf, Finset.mem_filter, Edge.tgt, Finset.mem_product, Finset.mem_univ,
      and_true] at he
    refine (hb.2.1 x j he.1 he.2).trans ?_
    rw [e3, e3]
    calc C₂ * t / L + 2 * (X / (L : ℝ) ^ 2) ≤ C₂ * t / L + 2 * (X / L) := by linarith [hXL]
      _ = (C₂ * t + 2 * X) / L := by ring
      _ ≤ (C₂ + 3 * d * C₂ + d * C₄) * t / L := by
        gcongr
        linarith [hXdef]
  · intro x i j hx hxi hxj hxij
    refine (hb.2.2 x i j hx hxi hxj hxij).trans ?_
    rw [e4, e4]
    calc C₂ * t / (L : ℝ) ^ 2 + 4 * (X / (L : ℝ) ^ 2) = (C₂ * t + 4 * X) / (L : ℝ) ^ 2 := by ring
      _ ≤ (C₂ + 3 * d * C₂ + d * C₄) * t / (L : ℝ) ^ 2 := by
        gcongr
        linarith [hXdef]
  · rw [hform]
    refine (abs_weighted_sum_sub_integral_le hd1 L hL hf (hsmooth 1) (M := C₂ * c / D)
      (fun z => (h2 D hD f hf z).1) (fun z => (h2 D hD f hf z).2.1) ū (u := u)
      (ε := X / (L : ℝ) ^ 2) (by positivity) (fun x hx => key x (hmemBox x hx))).trans ?_
    exact pairing_error_add_le_const_mul_div hC₂ hC₄ hc hD hL1

end LatticeHC

end
