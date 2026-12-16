import LatticeHC.Support.TwoScale.BoxPoincare
import LatticeHC.Support.TwoScale.BracketMean
import LatticeHC.Support.TwoScale.EnergySecondMoment
import LatticeHC.Support.TwoScale.GreenMeasurable
import LatticeHC.Support.TwoScale.HolderThree
import LatticeHC.Support.TwoScale.LocalNormMoment

/-!
# The Poincaré and weight terms of the expected Dirichlet error

Two of the three terms of the splitting `(u_L − U)² ≤ 3(u_L − φ)² + 3(φ − ū)² + 3(ū − U)²` in
Step 4 of the proof of `e:general-dirichlet` and `e:general-bracket`, where `φ` is the trial
function. The Poincaré term `E L^{−d} Σ_{x ∈ box} m (u_L − φ)²` is at most
`C (1 + D²) M^{2d+3} (K + B)² (r/L + C_r + 1/L)^{2/3}`: the Poincaré inequality on the box, the two
majorants of the energy of `u_L − φ`, and Hölder's inequality with exponents `6, 6, 3/2`, whose
real arithmetic is proved separately. The weight term is
`E L^{−d} Σ_{x ∈ box} m (ū − U)² ≤ ε² (1 + M^{2d})` when `|ū − U| ≤ ε` on the box. The third term,
the weighted distance between `φ` and `ū`, is bounded in `TrialDistanceMean`, and the three are
assembled in `DirichletMean`.
-/

open LatticeProb MeasureTheory
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LatticeHC

/-- The real arithmetic closing the Hölder bound: the product of the three fractional powers is at
most a constant times `(1 + D²) M^{2d+3} (K + B)² (r/L + C_r + 1/L)^{2/3}`. -/
private theorem holder_rpow_product_le_const_mul {CP Cl C8 Cg M D K B Cr : ℝ} (d L r : ℕ)
    (hCP : 0 ≤ CP) (hCl : 0 ≤ Cl) (hC8 : 0 ≤ C8) (hCg : 0 ≤ Cg) (hM : 1 ≤ M) (hK : 0 ≤ K)
    (hB : 0 ≤ B) (hCr : 0 ≤ Cr) (hrL : r ≤ L) (hr : 1 ≤ r) :
    CP * ((Cl * M ^ (12 * d)) ^ (1 / 6 : ℝ) *
      (C8 * M ^ 2 * (B ^ 4 + (K ^ 2 + K ^ 2) ^ 2)) ^ (1 / 6 : ℝ) *
      (Cg * (1 + D ^ 2) * M ^ 3 * ((K ^ 2 + K ^ 2) * r / L + K ^ 2 * Cr + B ^ 2 / L)) ^
        (2 / 3 : ℝ)) ≤
    CP * Cl ^ (1 / 6 : ℝ) * (5 * C8) ^ (1 / 6 : ℝ) * (2 * Cg) ^ (2 / 3 : ℝ) * (1 + D ^ 2) *
      M ^ (2 * d + 3) * ((K + B) ^ 2 * ((r : ℝ) / L + Cr + 1 / L) ^ (2 / 3 : ℝ)) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hM0 : 0 ≤ M := by linarith
  have hT : 0 ≤ K + B := by linarith
  obtain ⟨T, hTd⟩ : ∃ T : ℝ, T = K + B := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (r : ℝ) / L + Cr + 1 / L := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = 1 + D ^ 2 := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by rw [hTd]; exact hT
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have hS1 : 1 ≤ S := by rw [hS]; linarith [sq_nonneg D]
  have hS0 : 0 ≤ S := by linarith
  have hKT : K ≤ T := by rw [hTd]; linarith
  have hBT : B ≤ T := by rw [hTd]; linarith
  -- the first factor
  have h1 : (Cl * M ^ (12 * d)) ^ (1 / 6 : ℝ) = Cl ^ (1 / 6 : ℝ) * M ^ (2 * d) := by
    rw [Real.mul_rpow hCl (by positivity), ← Real.rpow_natCast_mul hM0]
    congr 1
    rw [← Real.rpow_natCast]
    push_cast
    congr 1
    ring
  -- the second factor
  have hS2 : B ^ 4 + (K ^ 2 + K ^ 2) ^ 2 ≤ 5 * T ^ 4 := by
    have a1 : B ^ 4 ≤ T ^ 4 := pow_le_pow_left₀ hB hBT 4
    have a2 : K ^ 4 ≤ T ^ 4 := pow_le_pow_left₀ hK hKT 4
    have e : (K ^ 2 + K ^ 2) ^ 2 = 4 * K ^ 4 := by ring
    rw [e]
    linarith
  have h2 : (C8 * M ^ 2 * (B ^ 4 + (K ^ 2 + K ^ 2) ^ 2)) ^ (1 / 6 : ℝ) ≤
      (5 * C8) ^ (1 / 6 : ℝ) * (M ^ (1 / 3 : ℝ) * T ^ (2 / 3 : ℝ)) := by
    have hle : C8 * M ^ 2 * (B ^ 4 + (K ^ 2 + K ^ 2) ^ 2) ≤ (5 * C8) * (M ^ 2 * T ^ 4) := by
      calc C8 * M ^ 2 * (B ^ 4 + (K ^ 2 + K ^ 2) ^ 2)
          ≤ C8 * M ^ 2 * (5 * T ^ 4) := by gcongr
        _ = (5 * C8) * (M ^ 2 * T ^ 4) := by ring
    refine (Real.rpow_le_rpow (by positivity) hle (by norm_num)).trans (le_of_eq ?_)
    rw [Real.mul_rpow (x := 5 * C8) (y := M ^ 2 * T ^ 4) (by positivity) (by positivity),
      Real.mul_rpow (x := M ^ 2) (y := T ^ 4) (by positivity) (by positivity),
      ← Real.rpow_natCast_mul hM0, ← Real.rpow_natCast_mul hT0]
    norm_num
  -- the third factor
  have hY : (K ^ 2 + K ^ 2) * r / L + K ^ 2 * Cr + B ^ 2 / L ≤ 2 * (T ^ 2 * X) := by
    have hK2 : K ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ hK hKT 2
    have hB2 : B ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ hB hBT 2
    have e1 : (K ^ 2 + K ^ 2) * r / L = (K ^ 2 + K ^ 2) * ((r : ℝ) / L) := by ring
    have e2 : B ^ 2 / (L : ℝ) = B ^ 2 * (1 / (L : ℝ)) := by ring
    have p1 : 0 ≤ (r : ℝ) / L := by positivity
    have p2 : 0 ≤ 1 / (L : ℝ) := by positivity
    have q1 : K ^ 2 * ((r : ℝ) / L) ≤ T ^ 2 * ((r : ℝ) / L) := mul_le_mul_of_nonneg_right hK2 p1
    have q2 : K ^ 2 * Cr ≤ T ^ 2 * Cr := mul_le_mul_of_nonneg_right hK2 hCr
    have q3 : B ^ 2 * (1 / (L : ℝ)) ≤ T ^ 2 * (1 / (L : ℝ)) :=
      mul_le_mul_of_nonneg_right hB2 p2
    have q4 : 0 ≤ T ^ 2 * Cr := by positivity
    have q6 : 0 ≤ T ^ 2 * (1 / (L : ℝ)) := by positivity
    have q5 : T ^ 2 * X = T ^ 2 * ((r : ℝ) / L) + T ^ 2 * Cr + T ^ 2 * (1 / (L : ℝ)) := by
      rw [hX]; ring
    rw [e1, e2]
    linarith
  have h3 : (Cg * S * M ^ 3 * ((K ^ 2 + K ^ 2) * r / L + K ^ 2 * Cr + B ^ 2 / L)) ^
      (2 / 3 : ℝ) ≤ (2 * Cg) ^ (2 / 3 : ℝ) * (S ^ (2 / 3 : ℝ) *
        (M ^ (2 : ℝ) * (T ^ (4 / 3 : ℝ) * X ^ (2 / 3 : ℝ)))) := by
    have hle : Cg * S * M ^ 3 * ((K ^ 2 + K ^ 2) * r / L + K ^ 2 * Cr + B ^ 2 / L) ≤
        (2 * Cg) * (S * (M ^ 3 * (T ^ 2 * X))) := by
      calc Cg * S * M ^ 3 * ((K ^ 2 + K ^ 2) * r / L + K ^ 2 * Cr + B ^ 2 / L)
          ≤ Cg * S * M ^ 3 * (2 * (T ^ 2 * X)) := by gcongr
        _ = (2 * Cg) * (S * (M ^ 3 * (T ^ 2 * X))) := by ring
    refine (Real.rpow_le_rpow (by positivity) hle (by norm_num)).trans (le_of_eq ?_)
    rw [Real.mul_rpow (x := 2 * Cg) (y := S * (M ^ 3 * (T ^ 2 * X))) (by positivity)
        (by positivity),
      Real.mul_rpow (x := S) (y := M ^ 3 * (T ^ 2 * X)) (by positivity) (by positivity),
      Real.mul_rpow (x := M ^ 3) (y := T ^ 2 * X) (by positivity) (by positivity),
      Real.mul_rpow (x := T ^ 2) (y := X) (by positivity) (by positivity),
      ← Real.rpow_natCast_mul hM0, ← Real.rpow_natCast_mul hT0]
    norm_num
  -- the small powers
  have hq : M ^ (1 / 3 : ℝ) ≤ M := by
    calc M ^ (1 / 3 : ℝ) ≤ M ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hM (by norm_num)
      _ = M := Real.rpow_one M
  have hs : S ^ (2 / 3 : ℝ) ≤ S := by
    calc S ^ (2 / 3 : ℝ) ≤ S ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num)
      _ = S := Real.rpow_one S
  have hM2 : M ^ (2 : ℝ) = M ^ 2 := by
    rw [← Real.rpow_natCast]; norm_num
  have hTT : T ^ (2 / 3 : ℝ) * T ^ (4 / 3 : ℝ) = T ^ 2 := by
    rw [← Real.rpow_add' hT0 (by norm_num), ← Real.rpow_natCast]
    norm_num
  rw [h1, ← hTd, ← hX, ← hS]
  rw [hM2] at h3
  have hP1 : 0 ≤ Cl ^ (1 / 6 : ℝ) * M ^ (2 * d) := by positivity
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left h2 hP1)
    h3 (by positivity) (by positivity)) hCP) ?_
  have hq0 : 0 ≤ M ^ (1 / 3 : ℝ) := by positivity
  have hs0 : 0 ≤ S ^ (2 / 3 : ℝ) := by positivity
  have hx0 : 0 ≤ X ^ (2 / 3 : ℝ) := by positivity
  have hP : 0 ≤ CP * Cl ^ (1 / 6 : ℝ) * (5 * C8) ^ (1 / 6 : ℝ) * (2 * Cg) ^ (2 / 3 : ℝ) := by
    positivity
  calc _ = (CP * Cl ^ (1 / 6 : ℝ) * (5 * C8) ^ (1 / 6 : ℝ) * (2 * Cg) ^ (2 / 3 : ℝ)) *
        ((S ^ (2 / 3 : ℝ) * M ^ (1 / 3 : ℝ)) * (M ^ (2 * d) * M ^ 2 *
          (T ^ (2 / 3 : ℝ) * T ^ (4 / 3 : ℝ)) * X ^ (2 / 3 : ℝ))) := by ring
    _ = (CP * Cl ^ (1 / 6 : ℝ) * (5 * C8) ^ (1 / 6 : ℝ) * (2 * Cg) ^ (2 / 3 : ℝ)) *
        ((S ^ (2 / 3 : ℝ) * M ^ (1 / 3 : ℝ)) * (M ^ (2 * d) * M ^ 2 * T ^ 2 *
          X ^ (2 / 3 : ℝ))) := by rw [hTT]
    _ ≤ (CP * Cl ^ (1 / 6 : ℝ) * (5 * C8) ^ (1 / 6 : ℝ) * (2 * Cg) ^ (2 / 3 : ℝ)) *
        ((S * M) * (M ^ (2 * d) * M ^ 2 * T ^ 2 * X ^ (2 / 3 : ℝ))) := by gcongr
    _ = _ := by ring

/-- **Hölder's bound for the Poincaré term**: if `A ≤ C_P Λ Z` pointwise, with `Z` (not
necessarily measurable) bounded by the measurable majorants `G₁`, `G₂`, then `E A` is at most
`C_P (E Λ⁶)^{1/6} (E G₂²)^{1/6} (E G₁)^{2/3}`. -/
private theorem lintegral_le_of_majorants {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Λ A : Ω → ENNReal) (Z G₁ G₂ : Ω → ℝ) (hΛ : AEMeasurable Λ μ) (hG₁ : Measurable G₁)
    (hG₂ : Measurable G₂) (hZ₀ : ∀ ω, 0 ≤ Z ω) (hZ₁ : ∀ ω, Z ω ≤ G₁ ω)
    (hZ₂ : ∀ ω, Z ω ≤ G₂ ω) {CP a b c : ℝ} (hCP : 0 ≤ CP) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c)
    (hA : ∀ ω, A ω ≤ ENNReal.ofReal CP * (Λ ω * ENNReal.ofReal (Z ω)))
    (hΛint : ∫⁻ ω, Λ ω ^ (6 : ℝ) ∂μ ≤ ENNReal.ofReal a)
    (hG₂int : ∫⁻ ω, ENNReal.ofReal (G₂ ω ^ 2) ∂μ ≤ ENNReal.ofReal b)
    (hG₁int : ∫⁻ ω, ENNReal.ofReal (G₁ ω) ∂μ ≤ ENNReal.ofReal c) :
    ∫⁻ ω, A ω ∂μ ≤
      ENNReal.ofReal (CP * (a ^ (1 / 6 : ℝ) * b ^ (1 / 6 : ℝ) * c ^ (2 / 3 : ℝ))) := by
  have hG₁' : AEMeasurable (fun ω => ENNReal.ofReal (G₁ ω)) μ :=
    (ENNReal.measurable_ofReal.comp hG₁).aemeasurable
  have hG₂' : AEMeasurable (fun ω => ENNReal.ofReal (G₂ ω)) μ :=
    (ENNReal.measurable_ofReal.comp hG₂).aemeasurable
  have h := lintegral_mul_le_of_le_of_le μ Λ (fun ω => ENNReal.ofReal (G₁ ω))
    (fun ω => ENNReal.ofReal (G₂ ω)) (fun ω => ENNReal.ofReal (Z ω)) hΛ hG₁' hG₂'
    (fun ω => ENNReal.ofReal_le_ofReal (hZ₁ ω)) (fun ω => ENNReal.ofReal_le_ofReal (hZ₂ ω))
  have e : ∀ ω, ENNReal.ofReal (G₂ ω) ^ (2 : ℝ) = ENNReal.ofReal (G₂ ω ^ 2) := fun ω => by
    rw [ENNReal.rpow_two, ENNReal.ofReal_pow ((hZ₀ ω).trans (hZ₂ ω))]
  simp only [e] at h
  calc ∫⁻ ω, A ω ∂μ
      ≤ ∫⁻ ω, ENNReal.ofReal CP * (Λ ω * ENNReal.ofReal (Z ω)) ∂μ := lintegral_mono hA
    _ = ENNReal.ofReal CP * ∫⁻ ω, Λ ω * ENNReal.ofReal (Z ω) ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal CP * ((ENNReal.ofReal a ^ (1 / 6 : ℝ)) *
          (ENNReal.ofReal b ^ (1 / 6 : ℝ)) * (ENNReal.ofReal c ^ (2 / 3 : ℝ))) := by
        refine mul_le_mul_right (h.trans ?_) _
        gcongr
    _ = _ := by
        rw [ENNReal.ofReal_rpow_of_nonneg ha (by norm_num),
          ENNReal.ofReal_rpow_of_nonneg hb (by norm_num),
          ENNReal.ofReal_rpow_of_nonneg hc (by norm_num), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hCP]

section

variable {d : ℕ}

/-- **The Poincaré term of the Dirichlet error**: the expected weighted square error
`E L^{−d} Σ_{x ∈ box} m (u_L − φ)²` is at most
`C (1 + D²) M^{2d+3} (K + B)² (r/L + C_r + 1/L)^{2/3}`: the Poincaré inequality on the box,
`Z ≤ gapMajorant`, `Z ≤ G₂`, and Hölder's inequality with two majorants. -/
theorem exists_lintegral_poincare_term_le (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (c : Ω → Edge d → ℝ) (hc : ∀ ω e, 0 < c ω e), (∀ e, Measurable fun ω => c ω e) →
      ∀ (m : Ω → Site d → ℝ), (∀ ω x, 0 ≤ m ω x) → (∀ x, Measurable fun ω => m ω x) →
      ∀ M : ℝ, 1 ≤ M → MomentBound μ c M 1 → MomentBound μ c M 2 → MomentBound μ c M (12 * d) →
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
      ∀ uL : Ω → Site d → ℝ, (∀ ω x, x ∉ openBox d L → uL ω x = 0) →
      (∀ ω, ∀ x ∈ openBox d L, (L : ℝ) ^ 2 * condLaplacian (c ω) (uL ω) x = m ω x * F x) →
      ∫⁻ ω, ENNReal.ofReal (((L : ℝ) ^ d)⁻¹ * ∑ x ∈ openBox d L,
          m ω x * (uL ω x - trialFunction L r ū (uD ω) x) ^ 2) ∂μ ≤
        ENNReal.ofReal (C * (1 + D ^ 2) * M ^ (2 * d + 3) *
          ((K + B) ^ 2 * ((r : ℝ) / L + Cr + 1 / L) ^ (2 / 3 : ℝ))) := by
  obtain ⟨CP, hCP, hPoinc⟩ := exists_box_weighted_poincare hd
  obtain ⟨Cl, hCl, hloc⟩ := exists_lintegral_localNorm_mul_rpow_six_le (show 1 ≤ d by omega)
  obtain ⟨C8, hC8, hsec⟩ := exists_lintegral_sq_solution_trial_energy_le hd
  obtain ⟨Cg, hCg, hgap⟩ := exists_lintegral_gapMajorant_le hd
  refine ⟨CP * Cl ^ (1 / 6 : ℝ) * (5 * C8) ^ (1 / 6 : ℝ) * (2 * Cg) ^ (2 / 3 : ℝ),
    by positivity, ?_⟩
  intro Ω _ μ _ c hc hcm m hm0 hmm M hM hmom1 hmom2 hmom12 hm12 hH3a hH3b D L r hr hrL Cr hCr
    hrate ū F hū0 hū K B hK hB hgrad hsd hF uN uD hpair uL huL0 huL
  have hr1 : 1 ≤ r := by omega
  have hL1 : 1 ≤ L := by omega
  have hM0 : 0 ≤ M := by linarith
  -- the energy and its two majorants
  obtain ⟨hZ₂, hG₂int⟩ := hsec μ c hc hcm m M hM hmom2 hH3a D L r hr1 hrL ū K K hK hgrad hsd
    hū0 uN uD hpair F B hB hF uL huL0 huL
  have hG₁int := hgap μ c hc hcm m hmm M hM hmom1 hmom2 hH3b D L r hr hrL Cr hCr hrate ū K K hK
    hgrad hsd F B hB hF
  have hΛint := hloc μ c hcm m hmm M hM hmom12 hm12 (0 : Site d) L
  have hZ₁ := fun ω => (abs_bracket_sub_le_and_energy_le hd (c ω) (hc ω) (m ω) F D L r hL1 hr1
    ū (uN ω) (uD ω) (hpair ω) hū0 hū (uL ω) (huL0 ω) (huL ω)).2
  have hZ₀ := fun ω => energy_latticeCube_nonneg (c ω) (hc ω) L
    (fun x => uL ω x - trialFunction L r ū (uD ω) x)
  have hA := fun ω => hPoinc (c ω) (hc ω) (m ω) (hm0 ω) L hL1
    (fun x => uL ω x - trialFunction L r ū (uD ω) x) (fun x hx => by
      rw [huL0 ω x hx, trialFunction_eq_zero_of_not_mem_openBox L r (c ω) (hc ω) D ū (uN ω)
        (uD ω) (hpair ω) hū0 hx, sub_zero])
  beta_reduce at hA
  -- measurability of the weight `Λ` and of the two majorants
  have hΛm : Measurable fun ω => localNorm (2 * d) (latticeCube (0 : Site d) L)
      (fun x => ENNReal.ofReal (m ω x)) *
      localNorm (2 * d) (latticeCube (0 : Site d) L) (nuField (c ω)) := by
    unfold localNorm
    exact ((measurable_avg _ (fun x ω => ENNReal.ofReal (m ω x) ^ (2 * d : ℝ))
      fun x => (hmm x).ennreal_ofReal.pow_const _).pow_const _).mul
      ((measurable_avg _ (fun x ω => nuField (c ω) x ^ (2 * d : ℝ))
        fun x => measurable_nuField_rpow c hcm x _).pow_const _)
  have hG₂m : Measurable fun ω => 2 * ((L : ℝ) ^ (-((d : ℝ) + 2)) *
        ∑ x ∈ openBox d L, ∑ z ∈ openBox d L,
          m ω x * F x * dirichletGreen (c ω) (openBox d L) x z * (m ω z * F z)) +
      4 * (K ^ 2 + (d : ℝ) ^ 2 * K ^ 2) *
        (((L : ℝ) ^ d)⁻¹ * ∑ e ∈ edgesOf (0 : Site d) L, faceWeight 0 L e * c ω e) := by
    refine (measurable_const.mul (measurable_const.mul (Finset.measurable_sum _ fun x _ =>
      Finset.measurable_sum _ fun z _ => ?_))).add (measurable_const.mul (measurable_const.mul
        (Finset.measurable_sum _ fun e _ => (hcm e).const_mul _)))
    exact (((hmm x).mul_const _).mul (measurable_dirichletGreen c hcm _ x z)).mul
      ((hmm z).mul_const _)
  have hbound := lintegral_le_of_majorants μ _ (fun ω => ENNReal.ofReal (((L : ℝ) ^ d)⁻¹ *
      ∑ x ∈ openBox d L, m ω x * (uL ω x - trialFunction L r ū (uD ω) x) ^ 2)) _ _ _
    hΛm.aemeasurable (measurable_gapMajorant c hc hcm m hmm D L r ū F) hG₂m hZ₀ hZ₁ hZ₂ hCP
    (by positivity) (by positivity) (by positivity)
    (fun ω => (hA ω).trans (le_of_eq (by ring))) hΛint hG₂int hG₁int
  refine hbound.trans (ENNReal.ofReal_le_ofReal ?_)
  exact holder_rpow_product_le_const_mul d L r hCP hCl hC8 hCg hM hK hB hCr hrL hr1

/-- **The weighted distance of `ū` to `U`**: if `|ū − U| ≤ ε` on the box and `E m^{2d} ≤ M^{2d}`
at every site, then `E L^{−d} Σ_{x ∈ box} m (ū − U)² ≤ ε² (1 + M^{2d})`: `m ≤ 1 + m^{2d}` and the
box has at most `L^d` sites. -/
theorem lintegral_ofReal_weight_sq_sub_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (m : Ω → Site d → ℝ) (hm0 : ∀ ω x, 0 ≤ m ω x)
    (hmm : ∀ x, Measurable fun ω => m ω x) (M : ℝ) (hM : 1 ≤ M) (hd : 1 ≤ d)
    (hmM : ∀ x, ∫⁻ ω, ENNReal.ofReal (m ω x) ^ (2 * d : ℝ) ∂μ ≤ ENNReal.ofReal M ^ (2 * d : ℝ))
    (L : ℕ) (hL : 1 ≤ L) (ū U : Site d → ℝ) (ε : ℝ)
    (hU : ∀ x ∈ openBox d L, |ū x - U x| ≤ ε) :
    ∫⁻ ω, ENNReal.ofReal (((L : ℝ) ^ d)⁻¹ * ∑ x ∈ openBox d L, m ω x * (ū x - U x) ^ 2) ∂μ ≤
      ENNReal.ofReal (ε ^ 2 * (1 + M ^ (2 * d))) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hLd : (0 : ℝ) < (L : ℝ) ^ d := pow_pos hL0 d
  have hM0 : 0 ≤ M := by linarith
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  -- the single-site bound
  have hsite : ∀ x, ∫⁻ ω, ENNReal.ofReal (m ω x) ∂μ ≤ 1 + ENNReal.ofReal M ^ (2 * d : ℝ) := by
    intro x
    have hp : ∀ ω, ENNReal.ofReal (m ω x) ≤ 1 + ENNReal.ofReal (m ω x) ^ (2 * d : ℝ) := by
      intro ω
      rcases le_or_gt (ENNReal.ofReal (m ω x)) 1 with h1 | h1
      · exact h1.trans le_self_add
      · calc ENNReal.ofReal (m ω x) = ENNReal.ofReal (m ω x) ^ (1 : ℝ) :=
              (ENNReal.rpow_one _).symm
          _ ≤ ENNReal.ofReal (m ω x) ^ (2 * d : ℝ) :=
              ENNReal.rpow_le_rpow_of_exponent_le h1.le (by linarith)
          _ ≤ _ := le_add_self
    calc ∫⁻ ω, ENNReal.ofReal (m ω x) ∂μ
        ≤ ∫⁻ ω, (1 + ENNReal.ofReal (m ω x) ^ (2 * d : ℝ)) ∂μ := lintegral_mono hp
      _ = 1 + ∫⁻ ω, ENNReal.ofReal (m ω x) ^ (2 * d : ℝ) ∂μ := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      _ ≤ _ := add_le_add_right (hmM x) _
  -- the pointwise bound
  have hpt : ∀ ω, ENNReal.ofReal (((L : ℝ) ^ d)⁻¹ * ∑ x ∈ openBox d L,
        m ω x * (ū x - U x) ^ 2) ≤
      ENNReal.ofReal (ε ^ 2) * (ENNReal.ofReal (((L : ℝ) ^ d)⁻¹) *
        ∑ x ∈ openBox d L, ENNReal.ofReal (m ω x)) := by
    intro ω
    have h1 : ∑ x ∈ openBox d L, m ω x * (ū x - U x) ^ 2 ≤ ε ^ 2 * ∑ x ∈ openBox d L, m ω x := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x hx => ?_
      have h2 : (ū x - U x) ^ 2 ≤ ε ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hU x hx) 2
      have := mul_le_mul_of_nonneg_left h2 (hm0 ω x)
      linarith
    calc _ ≤ ENNReal.ofReal (ε ^ 2 * (((L : ℝ) ^ d)⁻¹ * ∑ x ∈ openBox d L, m ω x)) := by
          apply ENNReal.ofReal_le_ofReal
          have := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hLd.le)
          linarith
      _ = _ := by
          rw [ENNReal.ofReal_mul (sq_nonneg ε), ENNReal.ofReal_mul (inv_nonneg.2 hLd.le),
            ENNReal.ofReal_sum_of_nonneg fun x _ => hm0 ω x]
  have hcard : ENNReal.ofReal (((L : ℝ) ^ d)⁻¹) * ((openBox d L).card : ENNReal) ≤ 1 := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (inv_nonneg.2 hLd.le)]
    refine ENNReal.ofReal_le_one.2 ?_
    rw [inv_mul_le_iff₀ hLd, mul_one]
    exact_mod_cast card_openBox_le_pow L
  have hMp : 1 + ENNReal.ofReal M ^ (2 * d : ℝ) = ENNReal.ofReal (1 + M ^ (2 * d)) := by
    have e : (2 * d : ℝ) = ((2 * d : ℕ) : ℝ) := by push_cast; ring
    rw [e, ENNReal.rpow_natCast, ENNReal.ofReal_add zero_le_one (by positivity),
      ENNReal.ofReal_one, ENNReal.ofReal_pow hM0]
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal (ε ^ 2) * (ENNReal.ofReal (((L : ℝ) ^ d)⁻¹) *
        ∑ x ∈ openBox d L, ENNReal.ofReal (m ω x)) ∂μ := lintegral_mono hpt
    _ = ENNReal.ofReal (ε ^ 2) * (ENNReal.ofReal (((L : ℝ) ^ d)⁻¹) *
        ∑ x ∈ openBox d L, ∫⁻ ω, ENNReal.ofReal (m ω x) ∂μ) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_finsetSum _ fun x _ => (hmm x).ennreal_ofReal]
    _ ≤ ENNReal.ofReal (ε ^ 2) * (ENNReal.ofReal (((L : ℝ) ^ d)⁻¹) *
        ((openBox d L).card • (1 + ENNReal.ofReal M ^ (2 * d : ℝ)))) := by
        gcongr
        exact Finset.sum_le_card_nsmul _ _ _ fun x _ => hsite x
    _ = ENNReal.ofReal (ε ^ 2) * ((ENNReal.ofReal (((L : ℝ) ^ d)⁻¹) *
        ((openBox d L).card : ENNReal)) * (1 + ENNReal.ofReal M ^ (2 * d : ℝ))) := by
        rw [nsmul_eq_mul]
        ring
    _ ≤ ENNReal.ofReal (ε ^ 2) * (1 * (1 + ENNReal.ofReal M ^ (2 * d : ℝ))) := by
        gcongr
    _ = ENNReal.ofReal (ε ^ 2 * (1 + M ^ (2 * d))) := by
        rw [one_mul, hMp, ENNReal.ofReal_mul (sq_nonneg ε)]

end

end LatticeHC

end
