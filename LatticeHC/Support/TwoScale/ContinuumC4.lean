import LatticeHC.External.SchauderInterior
import LatticeHC.Support.TwoScale.ContinuumC2
import LatticeHC.Support.TwoScale.MaxPrinciple
import LatticeHC.Support.TwoScale.SineSum

/-!
# Pure fourth derivatives of the Dirichlet inverse

The bound `|∂_i⁴u| ≤ C c3Norm f / D` on `ℝ^d` for `u = (−DΔ_Q)⁻¹ f`, granting `SchauderInterior`:
`w = ∂_i²u` is a sine series vanishing on `∂Q` with `−DΔw = ∂_i² sineSum f`, so the maximum
principle bounds `w` and the Schauder estimate bounds `∇²w`, whose `(e_i, e_i)` entry is `∂_i⁴u`.
-/

open MeasureTheory LatticeProb

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- Multiplying the coefficients of a rapidly decaying sine series by `-π² (k_i + 1)²` keeps every
polynomial moment summable. -/
theorem summable_pow_mul_abs_neg_sineFreqSq_mul {a : (Fin d → ℕ) → ℝ}
    (hs : ∀ m : ℕ, Summable fun k : Fin d → ℕ => dirichletEigenvalue k ^ m * |a k|) (i : Fin d)
    (m : ℕ) :
    Summable fun k : Fin d → ℕ =>
      dirichletEigenvalue k ^ m * |-(sineFreqSq i k * a k)| := by
  have hl : ∀ k : Fin d → ℕ, 0 ≤ dirichletEigenvalue k := dirichletEigenvalue_nonneg
  refine Summable.of_nonneg_of_le (fun k => by have := hl k; positivity) (fun k => ?_)
    (hs (m + 1))
  have h1 := sineFreqSq_le_dirichletEigenvalue i k
  have h2 := sineFreqSq_nonneg i k
  have h3 : 0 ≤ dirichletEigenvalue k ^ m * |a k| := by have := hl k; positivity
  rw [abs_neg, abs_mul, abs_of_nonneg h2, pow_succ]
  calc dirichletEigenvalue k ^ m * (sineFreqSq i k * |a k|)
      = sineFreqSq i k * (dirichletEigenvalue k ^ m * |a k|) := by ring
    _ ≤ dirichletEigenvalue k * (dirichletEigenvalue k ^ m * |a k|) :=
        mul_le_mul_of_nonneg_right h1 h3
    _ = dirichletEigenvalue k ^ m * dirichletEigenvalue k * |a k| := by ring

/-- The second derivative of a multiple of a sine mode in the direction `e_i`. -/
theorem iteratedFDeriv_two_const_mul_sineMode (a : ℝ) (k : Fin d → ℕ) (i : Fin d) (z : Euc d) :
    iteratedFDeriv ℝ 2 (fun w => a * sineMode k w) z
        ![EuclideanSpace.single i 1, EuclideanSpace.single i 1] =
      -(sineFreqSq i k * a) * sineMode k z := by
  have h := iteratedFDeriv_const_smul_apply' (𝕜 := ℝ) (i := (2 : ℕ)) (a := a) (f := sineMode k)
    (x := z) (contDiff_sineMode_nat k 2).contDiffAt
  simp only [smul_eq_mul] at h
  rw [h, smul_apply,
    iteratedFDeriv_two_self_apply (contDiff_sineMode k), dirDeriv_dirDeriv_sineMode, smul_eq_mul]
  unfold sineFreqSq
  ring

/-- **Second derivative of a sine series**: `∂_i² Σ_k a_k φ_k = Σ_k (−π²(k_i+1)² a_k) φ_k`. -/
theorem dirDeriv_dirDeriv_sineSeries {a : (Fin d → ℕ) → ℝ}
    (hs : ∀ m : ℕ, Summable fun k : Fin d → ℕ => dirichletEigenvalue k ^ m * |a k|) (i : Fin d)
    (z : Euc d) :
    dirDeriv (EuclideanSpace.single i 1) (dirDeriv (EuclideanSpace.single i 1) (sineSeries a)) z =
      sineSeries (fun k => -(sineFreqSq i k * a k)) z := by
  have hsum : Summable fun k : Fin d → ℕ => iteratedFDeriv ℝ 2
      (fun w => a k * sineMode k w) z :=
    Summable.of_norm_bounded ((hs 2).mul_left (Real.sqrt 2 ^ d * d ^ 2)) fun k =>
      norm_iteratedFDeriv_inverseTerm_le _ k 2 z
  rw [← iteratedFDeriv_two_self_apply (contDiff_sineSeries hs) z, iteratedFDeriv_sineSeries hs 2 z]
  have h := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Euc d) ℝ
    ![EuclideanSpace.single i 1, EuclideanSpace.single i 1]).map_tsum hsum
  simp only [ContinuousMultilinearMap.apply_apply] at h
  rw [h]
  refine tsum_congr fun k => ?_
  rw [iteratedFDeriv_two_const_mul_sineMode]

/-- **Sup bound of a sine series**: if the Laplacian of a rapidly decaying sine series is bounded
by `K` in the open cube, then the series is bounded by `K / 8` on `ℝ^d` (maximum principle on the
closed cube and reflection symmetry). -/
theorem abs_sineSeries_le_div_eight (hd : 1 ≤ d) {a : (Fin d → ℕ) → ℝ}
    (hs : ∀ m : ℕ, Summable fun k : Fin d → ℕ => dirichletEigenvalue k ^ m * |a k|) {K : ℝ}
    (hlap : ∀ z ∈ unitCube d, |laplacianSum (sineSeries a) z| ≤ K) (z : Euc d) :
    |sineSeries a z| ≤ K / 8 := by
  have hclosure : ∀ w ∈ closure (unitCube d), |sineSeries a w| ≤ K / 8 :=
    abs_le_of_abs_laplacian_le hd _
      (contDiff_sineSeries_nat hs 2) _
      (fun w hw => sineSeries_eq_zero_of_mem_closure_diff a hw) hlap
  obtain ⟨σ, n, hmem⟩ := exists_flipIso_add_mem_closedCube z
  have h := hclosure _ (closedCube_subset_closure_unitCube hmem)
  rwa [sineSeries_flipIso_add, abs_mul, abs_prod_ite_neg_one_eq_one, one_mul] at h

/-- The `n`-th iterated derivative of a smooth function along a constant direction is the `n`-fold
iterate of the directional derivative. -/
theorem iteratedFDeriv_const_apply_eq_iterate_dirDeriv {g : Euc d → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (v : Euc d) (n : ℕ) (z : Euc d) :
    iteratedFDeriv ℝ n g z (fun _ => v) = (dirDeriv v)^[n] g z := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    have hdiff : Differentiable ℝ (iteratedFDeriv ℝ n g) :=
      hg.differentiable_iteratedFDeriv (by exact_mod_cast ENat.coe_lt_top n)
    have h : HasFDerivAt (fun y => iteratedFDeriv ℝ n g y (fun _ => v))
        ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => Euc d) ℝ (fun _ => v)).comp
          (fderiv ℝ (iteratedFDeriv ℝ n g) z)) z :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => Euc d) ℝ
        (fun _ => v)).hasFDerivAt.comp z (hdiff z).hasFDerivAt
    have hfun : (fun y => iteratedFDeriv ℝ n g y (fun _ => v)) = (dirDeriv v)^[n] g :=
      funext ih
    calc iteratedFDeriv ℝ (n + 1) g z (fun _ => v)
        = fderiv ℝ (iteratedFDeriv ℝ n g) z v (fun _ => v) := by
          rw [iteratedFDeriv_succ_apply_left]
          rfl
      _ = fderiv ℝ (fun y => iteratedFDeriv ℝ n g y (fun _ => v)) z v := by
          rw [h.fderiv]
          rfl
      _ = dirDeriv v ((dirDeriv v)^[n] g) z := by
          rw [hfun]
          rfl
      _ = (dirDeriv v)^[n + 1] g z := by rw [Function.iterate_succ_apply']

/-- The fourth iterated derivative of a smooth function along a constant direction is the fourfold
directional derivative. -/
theorem iteratedFDeriv_four_self_apply {g : Euc d → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (z v : Euc d) :
    iteratedFDeriv ℝ 4 g z ![v, v, v, v] =
      dirDeriv v (dirDeriv v (dirDeriv v (dirDeriv v g))) z := by
  have h := iteratedFDeriv_const_apply_eq_iterate_dirDeriv hg v 4 z
  have e : (![v, v, v, v] : Fin 4 → Euc d) = fun _ => v := by
    funext j
    fin_cases j <;> rfl
  rw [e, h]
  rfl

/-- A second-order multilinear form evaluated on `(v, v)` with `‖v‖ ≤ 1` is bounded by its norm. -/
theorem abs_apply_self_le_norm (m : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Euc d) ℝ)
    {v : Euc d} (hv : ‖v‖ ≤ 1) : |m ![v, v]| ≤ ‖m‖ := by
  have h := m.le_opNorm ![v, v]
  rw [Fin.prod_univ_two] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs] at h
  have h1 : ‖v‖ * ‖v‖ ≤ 1 := by nlinarith [norm_nonneg v]
  calc |m ![v, v]| ≤ ‖m‖ * (‖v‖ * ‖v‖) := h
    _ ≤ ‖m‖ * 1 := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ = ‖m‖ := mul_one _

/-- The second derivative of the sine series of a test function in a unit direction is bounded by
`c3Norm`. -/
theorem abs_iteratedFDeriv_two_sineSum_apply_le (hd : 1 ≤ d) (f : Euc d → ℝ)
    (hf : Sobolev.IsTestFn (unitCube d) f) {v : Euc d} (hv : ‖v‖ ≤ 1) (z : Euc d) :
    |iteratedFDeriv ℝ 2 (sineSum f) z ![v, v]| ≤ c3Norm f :=
  (abs_apply_self_le_norm _ hv).trans ((sineSum_spec hd 1 one_pos f hf).2.2 2 (by norm_num) z)

/-- The second derivative of the sine series of a test function in a unit direction is
`c3Norm`-Lipschitz, since its third derivative is bounded by `c3Norm`. -/
theorem abs_iteratedFDeriv_two_sineSum_apply_sub_le (hd : 1 ≤ d) (f : Euc d → ℝ)
    (hf : Sobolev.IsTestFn (unitCube d) f) {v : Euc d} (hv : ‖v‖ ≤ 1) (x y : Euc d) :
    |iteratedFDeriv ℝ 2 (sineSum f) x ![v, v] - iteratedFDeriv ℝ 2 (sineSum f) y ![v, v]| ≤
      c3Norm f * dist x y := by
  set L : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Euc d) ℝ →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Euc d) ℝ ![v, v] with hL
  have hH : Differentiable ℝ (iteratedFDeriv ℝ 2 (sineSum f)) :=
    (contDiff_sineSum hd f hf).differentiable_iteratedFDeriv
      (show ((2 : ℕ) : WithTop ℕ∞) < ((⊤ : ℕ∞) : WithTop ℕ∞) by norm_cast)
  have hLn : ‖L‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun m => by
      rw [one_mul, Real.norm_eq_abs]
      exact abs_apply_self_le_norm m hv
  have hder : ∀ w, HasFDerivAt (fun z => L (iteratedFDeriv ℝ 2 (sineSum f) z))
      (L.comp (fderiv ℝ (iteratedFDeriv ℝ 2 (sineSum f)) w)) w := fun w =>
    L.hasFDerivAt.comp w (hH w).hasFDerivAt
  have h := (convex_univ (𝕜 := ℝ) (E := Euc d)).norm_image_sub_le_of_norm_fderiv_le
    (f := fun z => L (iteratedFDeriv ℝ 2 (sineSum f) z)) (C := c3Norm f) (x := y) (y := x)
    (fun w _ => (hder w).differentiableAt) (fun w _ => by
      rw [(hder w).fderiv]
      calc ‖L.comp (fderiv ℝ (iteratedFDeriv ℝ 2 (sineSum f)) w)‖
          ≤ ‖L‖ * ‖fderiv ℝ (iteratedFDeriv ℝ 2 (sineSum f)) w‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * ‖iteratedFDeriv ℝ 3 (sineSum f) w‖ := by
            rw [norm_fderiv_iteratedFDeriv]
            exact mul_le_mul_of_nonneg_right hLn (norm_nonneg _)
        _ ≤ c3Norm f := by
            rw [one_mul]
            exact (sineSum_spec hd 1 one_pos f hf).2.2 3 (by norm_num) w)
    (Set.mem_univ _) (Set.mem_univ _)
  rwa [Real.norm_eq_abs, ← dist_eq_norm] at h

/-- The sine series of `∂_i² u` for `u = (−DΔ_Q)⁻¹ f`: the coefficients are
`−π²(k_i+1)² (Dλ_k)⁻¹ ⟨f, φ_k⟩`. -/
def dirichletInverseSecond (D : ℝ) (f : Euc d → ℝ) (i : Fin d) (z : Euc d) : ℝ :=
  sineSeries (fun k => -(sineFreqSq i k * ((D * dirichletEigenvalue k)⁻¹ * sineCoeff f k))) z

/-- The coefficients of `∂_i² u` have every polynomial moment summable. -/
theorem summable_pow_mul_abs_dirichletInverseSecond (hd : 1 ≤ d) {D : ℝ} (hD : 0 < D)
    (f : Euc d → ℝ) (hf : Sobolev.IsTestFn (unitCube d) f) (i : Fin d) (m : ℕ) :
    Summable fun k : Fin d → ℕ => dirichletEigenvalue k ^ m *
      |-(sineFreqSq i k * ((D * dirichletEigenvalue k)⁻¹ * sineCoeff f k))| :=
  summable_pow_mul_abs_neg_sineFreqSq_mul (summable_pow_mul_abs_inverseCoeff hd hD f hf) i m

/-- The function `∂_i² u` is a smooth sine series. -/
theorem contDiff_dirichletInverseSecond (hd : 1 ≤ d) {D : ℝ} (hD : 0 < D) (f : Euc d → ℝ)
    (hf : Sobolev.IsTestFn (unitCube d) f) (i : Fin d) :
    ContDiff ℝ (⊤ : ℕ∞) (dirichletInverseSecond D f i) :=
  contDiff_sineSeries (summable_pow_mul_abs_dirichletInverseSecond hd hD f hf i)

/-- The second derivative of the Dirichlet inverse in the direction `e_i` is the series
`dirichletInverseSecond`. -/
theorem dirDeriv_dirDeriv_dirichletInverse (hd : 1 ≤ d) {D : ℝ} (hD : 0 < D) (f : Euc d → ℝ)
    (hf : Sobolev.IsTestFn (unitCube d) f) (i : Fin d) (z : Euc d) :
    dirDeriv (EuclideanSpace.single i 1) (dirDeriv (EuclideanSpace.single i 1)
      (dirichletInverse D f)) z = dirichletInverseSecond D f i z :=
  dirDeriv_dirDeriv_sineSeries (a := fun k => (D * dirichletEigenvalue k)⁻¹ * sineCoeff f k)
    (summable_pow_mul_abs_inverseCoeff hd hD f hf) i z

/-- **The fourth derivative as a second derivative of the series**: `∂_i⁴ u = ∂_i² w` for
`w = ∂_i² u`. -/
theorem iteratedFDeriv_four_dirichletInverse_eq (hd : 1 ≤ d) {D : ℝ} (hD : 0 < D) (f : Euc d → ℝ)
    (hf : Sobolev.IsTestFn (unitCube d) f) (i : Fin d) (z : Euc d) :
    iteratedFDeriv ℝ 4 (dirichletInverse D f) z
        ![EuclideanSpace.single i 1, EuclideanSpace.single i 1, EuclideanSpace.single i 1,
          EuclideanSpace.single i 1] =
      iteratedFDeriv ℝ 2 (dirichletInverseSecond D f i) z
        ![EuclideanSpace.single i 1, EuclideanSpace.single i 1] := by
  rw [iteratedFDeriv_four_self_apply (contDiff_dirichletInverse hd hD f hf) z,
    iteratedFDeriv_two_self_apply (contDiff_dirichletInverseSecond hd hD f hf i)]
  have h : dirDeriv (EuclideanSpace.single i 1) (dirDeriv (EuclideanSpace.single i 1)
      (dirichletInverse D f)) = dirichletInverseSecond D f i :=
    funext (dirDeriv_dirDeriv_dirichletInverse hd hD f hf i)
  rw [h]

/-- **The Laplacian of `∂_i² u`**: `Δ(∂_i² u) = −∂_i² F / D` for `F = sineSum f`, termwise. -/
theorem laplacianSum_dirichletInverseSecond (hd : 1 ≤ d) {D : ℝ} (hD : 0 < D) (f : Euc d → ℝ)
    (hf : Sobolev.IsTestFn (unitCube d) f) (i : Fin d) (z : Euc d) :
    laplacianSum (dirichletInverseSecond D f i) z =
      -(iteratedFDeriv ℝ 2 (sineSum f) z
        ![EuclideanSpace.single i 1, EuclideanSpace.single i 1]) / D := by
  have hF : iteratedFDeriv ℝ 2 (sineSum f) z
      ![EuclideanSpace.single i 1, EuclideanSpace.single i 1] =
      ∑' k : Fin d → ℕ, -(sineFreqSq i k * sineCoeff f k) * sineMode k z := by
    rw [iteratedFDeriv_two_self_apply (contDiff_sineSum hd f hf)]
    exact dirDeriv_dirDeriv_sineSeries (a := sineCoeff f) (summable_pow_mul_abs_sineCoeff hd f hf)
      i z
  rw [hF]
  unfold dirichletInverseSecond
  rw [laplacianSum_sineSeries (summable_pow_mul_abs_dirichletInverseSecond hd hD f hf i) z,
    ← tsum_neg, ← tsum_div_const]
  refine tsum_congr fun k => ?_
  have hl := (dirichletEigenvalue_pos hd k).ne'
  have hD' := hD.ne'
  field_simp

/-- **Sup bound of `∂_i² u`**: `|∂_i² u| ≤ c3Norm f / (8D)` on `ℝ^d`. -/
theorem abs_dirichletInverseSecond_le (hd : 1 ≤ d) {D : ℝ} (hD : 0 < D) (f : Euc d → ℝ)
    (hf : Sobolev.IsTestFn (unitCube d) f) (i : Fin d) (z : Euc d) :
    |dirichletInverseSecond D f i z| ≤ c3Norm f / D / 8 := by
  refine abs_sineSeries_le_div_eight hd (summable_pow_mul_abs_dirichletInverseSecond hd hD f hf i)
    (fun w _ => ?_) z
  show |laplacianSum (dirichletInverseSecond D f i) w| ≤ c3Norm f / D
  rw [laplacianSum_dirichletInverseSecond hd hD f hf i w, abs_div, abs_neg, abs_of_pos hD]
  exact div_le_div_of_nonneg_right
    (abs_iteratedFDeriv_two_sineSum_apply_le hd f hf (by simp) w) hD.le

/-- **The pure fourth derivatives of the Dirichlet inverse**: granting `SchauderInterior`,
there is `C(d)` such that for every test function `f` of the unit cube and `D > 0`,
`|∂_i⁴ u| ≤ C c3Norm f / D` on `ℝ^d` for `u = (−DΔ_Q)⁻¹ f`. Route: `w = ∂_i² u` is the sine series
with coefficients `−π²(k_i+1)²(Dλ_k)⁻¹⟨f, φ_k⟩`, vanishes on `∂Q`, and `−DΔw = ∂_i² sineSum f`
(termwise), with `|∂_i² sineSum f| ≤ c3Norm f`; so `|w| ≤ c3Norm f/(8D)` (maximum principle and
reflection symmetry), and the Schauder estimate with `α = 1/2` (Hölder bound from
`‖∇³ sineSum f‖ ≤ c3Norm f`) bounds `‖∇²w‖`, whose `(e_i, e_i)` entry is `∂_i⁴ u`. -/
theorem exists_abs_fourth_deriv_dirichletInverse_le (hd : 1 ≤ d)
    (hSch : LatticeHC.External.SchauderInterior d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (D : ℝ), 0 < D → ∀ f : Euc d → ℝ, Sobolev.IsTestFn (unitCube d) f →
      ∀ (z : Euc d) (i : Fin d), |iteratedFDeriv ℝ 4 (dirichletInverse D f) z
        ![EuclideanSpace.single i 1, EuclideanSpace.single i 1, EuclideanSpace.single i 1,
          EuclideanSpace.single i 1]| ≤ C * c3Norm f / D := by
  obtain ⟨C₀, hC₀⟩ := hSch (1 / 2) (by norm_num) (by norm_num)
  refine ⟨3 * max C₀ 0, by positivity, fun D hD f hf z i => ?_⟩
  have he1 : ‖(EuclideanSpace.single i 1 : Euc d)‖ ≤ 1 := by simp
  have hc : 0 ≤ c3Norm f := (abs_nonneg _).trans (abs_le_c3Norm hf 0)
  have hcD : 0 ≤ c3Norm f / D := div_nonneg hc hD.le
  have hLap := laplacianSum_dirichletInverseSecond hd hD f hf i
  have hsch := hC₀ (dirichletInverseSecond D f i) z (c3Norm f / D / 8) (2 * c3Norm f / D)
    (contDiff_sineSeries_nat (summable_pow_mul_abs_dirichletInverseSecond hd hD f hf i) 2)
    (fun x _ => abs_dirichletInverseSecond_le hd hD f hf i x) (fun x hx y hy => by
      change |laplacianSum (dirichletInverseSecond D f i) x| ≤ _ ∧
        |laplacianSum (dirichletInverseSecond D f i) x -
          laplacianSum (dirichletInverseSecond D f i) y| ≤ _
      rw [hLap x, hLap y]
      have hxy : dist x y ≤ 4 := by
        have h1 := Metric.mem_closedBall.1 hx
        have h2 := Metric.mem_closedBall.1 hy
        have := dist_triangle_right x y z
        linarith
      refine ⟨?_, ?_⟩
      · rw [abs_div, abs_neg, abs_of_pos hD]
        have := abs_iteratedFDeriv_two_sineSum_apply_le hd f hf he1 x
        calc |iteratedFDeriv ℝ 2 (sineSum f) x
              ![EuclideanSpace.single i 1, EuclideanSpace.single i 1]| / D ≤ c3Norm f / D :=
              div_le_div_of_nonneg_right this hD.le
          _ ≤ 2 * c3Norm f / D := div_le_div_of_nonneg_right (by linarith) hD.le
      · have e : -(iteratedFDeriv ℝ 2 (sineSum f) x
              ![EuclideanSpace.single i 1, EuclideanSpace.single i 1]) / D -
            -(iteratedFDeriv ℝ 2 (sineSum f) y
              ![EuclideanSpace.single i 1, EuclideanSpace.single i 1]) / D =
            (iteratedFDeriv ℝ 2 (sineSum f) y
              ![EuclideanSpace.single i 1, EuclideanSpace.single i 1] -
            iteratedFDeriv ℝ 2 (sineSum f) x
              ![EuclideanSpace.single i 1, EuclideanSpace.single i 1]) / D := by
          ring
        rw [e, abs_div, abs_of_pos hD]
        have h1 := abs_iteratedFDeriv_two_sineSum_apply_sub_le hd f hf he1 y x
        have h2 := le_two_mul_rpow_half_of_le_four dist_nonneg hxy
        rw [dist_comm y x] at h1
        calc |iteratedFDeriv ℝ 2 (sineSum f) y
                ![EuclideanSpace.single i 1, EuclideanSpace.single i 1] -
              iteratedFDeriv ℝ 2 (sineSum f) x
                ![EuclideanSpace.single i 1, EuclideanSpace.single i 1]| / D
            ≤ c3Norm f * dist x y / D := div_le_div_of_nonneg_right h1 hD.le
          _ ≤ c3Norm f * (2 * dist x y ^ (1 / 2 : ℝ)) / D :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hc) hD.le
          _ = 2 * c3Norm f / D * dist x y ^ (1 / 2 : ℝ) := by ring)
    z (Metric.mem_closedBall_self zero_le_one)
  rw [iteratedFDeriv_four_dirichletInverse_eq hd hD f hf i z]
  calc |iteratedFDeriv ℝ 2 (dirichletInverseSecond D f i) z
        ![EuclideanSpace.single i 1, EuclideanSpace.single i 1]|
      ≤ ‖iteratedFDeriv ℝ 2 (dirichletInverseSecond D f i) z‖ :=
        abs_apply_self_le_norm _ he1
    _ ≤ C₀ * (c3Norm f / D / 8 + 2 * c3Norm f / D) := hsch
    _ ≤ max C₀ 0 * (c3Norm f / D / 8 + 2 * c3Norm f / D) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ max C₀ 0 * (3 * (c3Norm f / D)) := by
        refine mul_le_mul_of_nonneg_left ?_ (le_max_right _ _)
        have : 2 * c3Norm f / D = 2 * (c3Norm f / D) := by ring
        linarith
    _ = 3 * max C₀ 0 * c3Norm f / D := by ring

end LatticeHC

end
