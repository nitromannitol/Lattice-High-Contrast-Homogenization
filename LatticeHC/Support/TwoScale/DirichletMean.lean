import LatticeHC.Support.TwoScale.DirichletTerms
import LatticeHC.Support.TwoScale.TrialDistanceMean

/-!
# The expected Dirichlet error for a fixed tile size

Step 4 of the proof of `e:general-dirichlet` and `e:general-bracket`:
`E L^{−d} Σ_{x ∈ box} m (u_L − U)² ≤ C (1 + D²) M^{2d+3} ((K + B)² (r/L + C_r + 1/L)^{2/3} + ε²)`,
through the Poincaré inequality on the box, Hölder's inequality with the two majorants of the
energy of `u_L − φ`, the weighted distance between the trial function and `ū`, and `|ū − U| ≤ ε`.
This module assembles the three term bounds, the first and third from `DirichletTerms` and the
second from `TrialDistanceMean`: the pointwise splitting of the error at the intermediate
functions `φ` and `ū`, the expectation of a sum of three terms, and the real arithmetic that adds
the three bounds.
-/

open LatticeProb MeasureTheory
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LatticeHC

/-- The weighted square error splits at two intermediate functions:
`Σ w (u − U)² ≤ 3 Σ w (u − p)² + 3 Σ w (p − v)² + 3 Σ w (v − U)²`. -/
private theorem sum_mul_sq_sub_le_three_mul {ι : Type*} (S : Finset ι) (w u p v U : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) :
    ∑ i ∈ S, w i * (u i - U i) ^ 2 ≤ 3 * ∑ i ∈ S, w i * (u i - p i) ^ 2 +
      3 * ∑ i ∈ S, w i * (p i - v i) ^ 2 + 3 * ∑ i ∈ S, w i * (v i - U i) ^ 2 := by
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  have h := mul_nonneg (hw i hi) (add_nonneg (add_nonneg
    (sq_nonneg (u i - p i - (p i - v i))) (sq_nonneg (p i - v i - (v i - U i))))
    (sq_nonneg (u i - p i - (v i - U i))))
  linarith

/-- The real arithmetic closing the Dirichlet error: the three terms add up, after the factors `3`
are absorbed, to a constant times `(1 + D²) M^{2d+3} ((K + B)² X^{2/3} + ε²)` with
`X = r/L + C_r + 1/L`, using `(r/L)² ≤ X^{2/3}`. -/
private theorem dirichlet_error_sum_le_const_mul {CA Ct M D K B Cr ε : ℝ} (d L r : ℕ)
    (hCA : 0 ≤ CA) (hCt : 0 ≤ Ct) (hM : 1 ≤ M) (hK : 0 ≤ K) (hB : 0 ≤ B) (hCr : 0 ≤ Cr)
    (hrL : r ≤ L) (hr : 1 ≤ r) :
    3 * (CA * (1 + D ^ 2) * M ^ (2 * d + 3) *
        ((K + B) ^ 2 * ((r : ℝ) / L + Cr + 1 / L) ^ (2 / 3 : ℝ))) +
      3 * (Ct * M ^ (2 * d) * K ^ 2 * ((r : ℝ) / L) ^ 2) + 3 * (ε ^ 2 * (1 + M ^ (2 * d))) ≤
    (3 * CA + 3 * Ct + 6) * (1 + D ^ 2) * M ^ (2 * d + 3) *
      ((K + B) ^ 2 * ((r : ℝ) / L + Cr + 1 / L) ^ (2 / 3 : ℝ) + ε ^ 2) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hM0 : 0 ≤ M := by linarith
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (r : ℝ) / L := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (r : ℝ) / L + Cr + 1 / L := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = 1 + D ^ 2 := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = K + B := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; positivity
  have hu1 : u ≤ 1 := by
    rw [hu, div_le_one hL0]
    exact_mod_cast hrL
  have huX : u ≤ X := by
    rw [hu, hX]
    have : 0 ≤ 1 / (L : ℝ) := by positivity
    linarith
  have hX0 : 0 ≤ X := hu0.le.trans huX
  have hS1 : 1 ≤ S := by rw [hS]; linarith [sq_nonneg D]
  have hS0 : 0 ≤ S := by linarith
  have hKT : K ≤ T := by rw [hT]; linarith
  have hT0 : 0 ≤ T := hK.trans hKT
  -- `u² ≤ X^{2/3}`
  have hux : u ^ 2 ≤ X ^ (2 / 3 : ℝ) := by
    have h1 : u ^ 2 ≤ u := by nlinarith
    have h2 : u ^ (1 : ℝ) ≤ u ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hu0 hu1 (by norm_num)
    rw [Real.rpow_one] at h2
    exact h1.trans (h2.trans (Real.rpow_le_rpow hu0.le huX (by norm_num)))
  -- the powers of `M`
  have hP1 : 1 ≤ M ^ (2 * d) := one_le_pow₀ hM
  have hP3 : M ^ (2 * d) ≤ M ^ (2 * d + 3) := pow_le_pow_right₀ hM (by omega)
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = M ^ (2 * d + 3) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = M ^ (2 * d) := ⟨_, rfl⟩
  rw [← hP] at hP3
  rw [← hQ] at hP1
  have hP0 : 0 ≤ P := by linarith
  have hQ0 : 0 ≤ Q := by linarith
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = S * P := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  have hQW : Q ≤ W := by
    rw [hW]
    have := mul_le_mul_of_nonneg_right hS1 hP0
    linarith
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = X ^ (2 / 3 : ℝ) := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  rw [← hx] at hux
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = ε ^ 2 := ⟨_, rfl⟩
  have he0 : 0 ≤ e := by rw [he]; positivity
  rw [← hX, ← hu, ← hS, ← hT, ← he, ← hP, ← hQ, ← hx]
  have hT2 : K ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ hK hKT 2
  have hY0 : 0 ≤ T ^ 2 * x := by positivity
  -- the second term
  have t2 : Ct * Q * K ^ 2 * u ^ 2 ≤ Ct * (W * (T ^ 2 * x)) := by
    calc Ct * Q * K ^ 2 * u ^ 2 ≤ Ct * W * T ^ 2 * x := by gcongr
      _ = Ct * (W * (T ^ 2 * x)) := by ring
  -- the third term
  have t3 : e * (1 + Q) ≤ 2 * (W * e) := by
    have h1 : e * (1 + Q) ≤ e * (2 * W) := mul_le_mul_of_nonneg_left (by linarith) he0
    linarith
  have f1 : 0 ≤ W * (T ^ 2 * x) := by positivity
  have f2 : 0 ≤ W * e := by positivity
  have f3 : 0 ≤ CA * (W * e) := by positivity
  have f4 : 0 ≤ Ct * (W * e) := by positivity
  have e1 : CA * S * P * (T ^ 2 * x) = CA * (W * (T ^ 2 * x)) := by rw [hW]; ring
  have e2 : (3 * CA + 3 * Ct + 6) * S * P * (T ^ 2 * x + e) =
      (3 * CA + 3 * Ct + 6) * (W * (T ^ 2 * x)) + (3 * CA + 3 * Ct + 6) * (W * e) := by
    rw [hW]; ring
  rw [e1, e2]
  linarith

variable {d : ℕ}

/-- **The expected Dirichlet error for a fixed tile size** (Step 4 of the proof of
`e:general-dirichlet` and `e:general-bracket`): there is `C(d)` such that, under the moment bounds
of order `1`, `2`, `2d`, `12d` of `c^{±1}` and `2d`, `12d` of `m`, both bounds of (H3), tiles of
side `2 ≤ r ≤ L` with coarse rate `C_r`, the homogenized discrete solution `ū` of source `F` with
`L|∇ū|`, `L²|∇²ū| ≤ K`, `|F| ≤ B`, Dirichlet optimizers measurable in `ω`, `u_L` solving
`L² L_c u_L = mF`, and `|ū − U| ≤ ε` on the box,
`E L^{−d} Σ_{x ∈ box} m (u_L − U)² ≤ C (1 + D²) M^{2d+3} ((K + B)² (r/L + C_r + 1/L)^{2/3} + ε²)`:
`(u_L − U)² ≤ 3(u_L − φ)² + 3(φ − ū)² + 3(ū − U)²`; the first through the Poincaré inequality on
the box, `Z ≤ gapMajorant`, `Z ≤ G₂`, and Hölder's inequality with two majorants; the second by
`exists_lintegral_trial_distance_le`; the third by `E m ≤ 1 + M^{2d}`. -/
theorem exists_lintegral_dirichlet_sub_le (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (c : Ω → Edge d → ℝ) (hc : ∀ ω e, 0 < c ω e), (∀ e, Measurable fun ω => c ω e) →
      ∀ (m : Ω → Site d → ℝ), (∀ ω x, 0 ≤ m ω x) → (∀ x, Measurable fun ω => m ω x) →
      ∀ M : ℝ, 1 ≤ M → MomentBound μ c M 1 → MomentBound μ c M 2 → MomentBound μ c M (2 * d) →
      MomentBound μ c M (12 * d) →
      (∀ x, ∫⁻ ω, ENNReal.ofReal (m ω x) ^ (2 * d : ℝ) ∂μ ≤ ENNReal.ofReal M ^ (2 * d : ℝ)) →
      (∀ x, ∫⁻ ω, ENNReal.ofReal (m ω x) ^ (12 * d : ℝ) ∂μ ≤ ENNReal.ofReal M ^ (12 * d : ℝ)) →
      (∀ (U : Finset (Site d)) (a : Site d → ℝ), (∀ x, x ∉ U → a x = 0) →
        eLpNorm (fun ω => ∑ x ∈ U, ∑ z ∈ U,
            m ω x * a x * dirichletGreen (c ω) U x z * (m ω z * a z)) 2 μ ≤
          ENNReal.ofReal (M * kernelForm U a)) →
      (∀ (U : Finset (Site d)) (a : Site d → ℝ), (∀ x, x ∉ U → a x = 0) →
        eLpNorm (fun ω => ∑ x ∈ U, a x * (m ω x - 1)) 4 μ ≤
          ENNReal.ofReal (M * Real.sqrt (kernelForm U a))) →
      ∀ (D : ℝ) (L r : ℕ), 2 ≤ r → r ≤ L → ∀ Cr : ℝ, 0 ≤ Cr →
      (∀ y ∈ tileIndex d L r,
        ∫⁻ ω, ‖coarseA (c ω) (tileCorner r y) r (fun e _ => hc ω e) -
            D • (1 : Matrix (Fin d) (Fin d) ℝ)‖ₑ ∂μ +
          ∫⁻ ω, ‖coarseB (c ω) (tileCorner r y) r (fun e _ => hc ω e) -
            D⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)‖ₑ ∂μ ≤ ENNReal.ofReal Cr) →
      ∀ (ū F : Site d → ℝ), (∀ x, x ∉ openBox d L → ū x = 0) →
      (∀ x ∈ openBox d L,
        (L : ℝ) ^ 2 * D * ∑ i, (2 * ū x - ū (x + unit i) - ū (x - unit i)) = F x) →
      ∀ (K B : ℝ), 0 ≤ K → 0 ≤ B →
      (∀ e ∈ edgesOf (0 : Site d) L, |ū e.tgt - ū e.src| ≤ K / L) →
      (∀ (x : Site d) (i j : Fin d), x ∈ latticeCube (0 : Site d) L →
        x + unit i ∈ latticeCube (0 : Site d) L → x + unit j ∈ latticeCube (0 : Site d) L →
        x + unit i + unit j ∈ latticeCube (0 : Site d) L →
        |ū (x + unit i + unit j) - ū (x + unit i) - ū (x + unit j) + ū x| ≤ K / (L : ℝ) ^ 2) →
      (∀ x, |F x| ≤ B) →
      ∀ (uN uD : Ω → (Fin d → ℕ) → Site d → ℝ),
      (∀ ω y, IsOptimizerPair (c ω) (tileCorner r y) r (fun e _ => hc ω e) (tileSlope ū r y)
        (D • tileSlope ū r y) (uN ω y) (uD ω y)) →
      (∀ y x, x ∈ latticeCube (tileCorner r y) r → Measurable fun ω => uD ω y x) →
      ∀ uL : Ω → Site d → ℝ, (∀ ω x, x ∉ openBox d L → uL ω x = 0) →
      (∀ ω, ∀ x ∈ openBox d L, (L : ℝ) ^ 2 * condLaplacian (c ω) (uL ω) x = m ω x * F x) →
      ∀ (U : Site d → ℝ) (ε : ℝ), (∀ x ∈ openBox d L, |ū x - U x| ≤ ε) →
      ∫⁻ ω, ENNReal.ofReal ((L : ℝ) ^ (-(d : ℝ)) * ∑ x ∈ openBox d L,
          m ω x * (uL ω x - U x) ^ 2) ∂μ ≤
        ENNReal.ofReal (C * (1 + D ^ 2) * M ^ (2 * d + 3) *
          ((K + B) ^ 2 * ((r : ℝ) / L + Cr + 1 / L) ^ (2 / 3 : ℝ) + ε ^ 2)) := by
  obtain ⟨CA, hCA, hA⟩ := exists_lintegral_poincare_term_le hd
  obtain ⟨Ct, hCt, ht⟩ := exists_lintegral_trial_distance_le hd
  refine ⟨3 * CA + 3 * Ct + 6, by positivity, ?_⟩
  intro Ω _ μ _ c hc hcm m hm0 hmm M hM hmom1 hmom2 hmom2d hmom12 hmM hm12 hH3a hH3b D L r hr
    hrL Cr hCr hrate ū F hū0 hū K B hK hB hgrad hsd hF uN uD hpair hmeasD uL huL0 huL U ε hU
  have hr1 : 1 ≤ r := by omega
  have hL1 : 1 ≤ L := by omega
  have hM0 : 0 ≤ M := by linarith
  rw [Real.rpow_neg (Nat.cast_nonneg L), Real.rpow_natCast (L : ℝ) d]
  -- the three expectations
  have hAint := hA μ c hc hcm m hm0 hmm M hM hmom1 hmom2 hmom12 hm12 hH3a hH3b D L r hr hrL Cr
    hCr hrate ū F hū0 hū K B hK hB hgrad hsd hF uN uD hpair uL huL0 huL
  have hBint := ht μ c hc hcm m hm0 hmm M hM hmom2d hmM D L r hr1 hrL ū K hgrad uN uD hpair
  have hCint := lintegral_ofReal_weight_sq_sub_le μ m hm0 hmm M hM (by omega) hmM L hL1 ū U ε hU
  -- the pointwise splitting
  have hpt : ∀ ω, ((L : ℝ) ^ d)⁻¹ * ∑ x ∈ openBox d L, m ω x * (uL ω x - U x) ^ 2 ≤
      3 * (((L : ℝ) ^ d)⁻¹ * ∑ x ∈ openBox d L,
        m ω x * (uL ω x - trialFunction L r ū (uD ω) x) ^ 2) +
      3 * (((L : ℝ) ^ d)⁻¹ * ∑ x ∈ openBox d L,
        m ω x * (trialFunction L r ū (uD ω) x - ū x) ^ 2) +
      3 * (((L : ℝ) ^ d)⁻¹ * ∑ x ∈ openBox d L, m ω x * (ū x - U x) ^ 2) := by
    intro ω
    have h := sum_mul_sq_sub_le_three_mul (openBox d L) (m ω) (uL ω)
      (trialFunction L r ū (uD ω)) ū U (fun x _ => hm0 ω x)
    have := mul_le_mul_of_nonneg_left h (inv_nonneg.2 (pow_nonneg (Nat.cast_nonneg L) d))
    linarith
  refine (lintegral_ofReal_le_sum_mul_add_of_le μ (Finset.univ : Finset (Fin 2)) _ _
    ![fun ω => ((L : ℝ) ^ d)⁻¹ * ∑ x ∈ openBox d L,
        m ω x * (trialFunction L r ū (uD ω) x - ū x) ^ 2,
      fun ω => ((L : ℝ) ^ d)⁻¹ * ∑ x ∈ openBox d L, m ω x * (ū x - U x) ^ 2]
    (fun _ => 3) ![?b1, ?b2] 3 _ (fun _ _ => by norm_num) ?hB (by norm_num) (by positivity) ?hGm
    (fun ω => ?hF) ?hG hAint).trans (ENNReal.ofReal_le_ofReal ?hfinal)
  case hG =>
    intro i _
    fin_cases i
    exacts [hBint, hCint]
  case hB =>
    intro i _
    fin_cases i <;> simp <;> positivity
  case hGm =>
    intro i _
    fin_cases i
    · exact measurable_const.mul (Finset.measurable_sum _ fun x _ => (hmm x).mul
        (((measurable_trialFunction_apply L r ū uD hmeasD x).sub_const _).pow_const 2))
    · exact measurable_const.mul (Finset.measurable_sum _ fun x _ => (hmm x).mul_const _)
  case hF =>
    simp only [Fin.sum_univ_two, Matrix.cons_val]
    linarith [hpt ω]
  case hfinal =>
    simp only [Fin.sum_univ_two, Matrix.cons_val]
    linarith [dirichlet_error_sum_le_const_mul (D := D) (ε := ε) d L r hCA hCt hM hK hB hCr hrL hr1]

end LatticeHC

end
