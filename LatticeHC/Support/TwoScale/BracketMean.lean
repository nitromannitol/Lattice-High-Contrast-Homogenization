import LatticeHC.Support.TwoScale.BracketPointwise
import LatticeHC.Support.TwoScale.CorrectorSourceMean
import LatticeHC.Support.TwoScale.EnergyMean
import LatticeHC.Support.TwoScale.FluctPairing
import LatticeHC.Support.TwoScale.GapMeasurable

/-!
# The expected bracket error for a fixed tile size

Estimate `e:local-corrector`:
`E |Q_L − ⟨F, ū⟩_L| ≤ C (1 + D²) M^{2d+3} (K + B)² (r/L + L^{−1/2} + C_r)`, from the pointwise
bracket decomposition and the expectations of the fluctuation pairing, the corrector pairing, the
energy error and the gap majorant.
-/

open LatticeProb MeasureTheory
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LatticeHC

/-- The real arithmetic closing the expected bracket bound: the four bounds on the fluctuation
pairing, the corrector pairing, the energy error and the gap majorant add up to a constant times
`(1 + D²) M^{2d+3} (K + B)² (r/L + L^{−1/2} + C_r)`. -/
private theorem bracket_mean_sum_le_const_mul_pow {Ca Cc Ce Cg M D K B Cr : ℝ} (d L r : ℕ)
    (hCa : 0 ≤ Ca) (hCc : 0 ≤ Cc) (hCe : 0 ≤ Ce) (hCg : 0 ≤ Cg) (hM : 1 ≤ M) (hK : 0 ≤ K)
    (hB : 0 ≤ B) (hCr : 0 ≤ Cr) (hL : 1 ≤ L) :
    2 * (Ca * M * (B * K) / Real.sqrt L) + 2 * (Cc * M ^ (2 * d) * B * K * r / L) +
      Ce * (1 + D ^ 2) * M * ((K ^ 2 + K ^ 2) * r / L + K ^ 2 * Cr) +
      Cg * (1 + D ^ 2) * M ^ 3 * ((K ^ 2 + K ^ 2) * r / L + K ^ 2 * Cr + B ^ 2 / L) ≤
    (2 * Ca + 2 * Cc + 2 * Ce + 2 * Cg) * (1 + D ^ 2) * M ^ (2 * d + 3) * (K + B) ^ 2 *
      ((r : ℝ) / L + 1 / Real.sqrt L + Cr) := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hM0 : 0 ≤ M := by linarith
  have hsq : 0 < Real.sqrt L := Real.sqrt_pos.2 hL0
  have hsqL : Real.sqrt L ≤ L := Real.sqrt_le_iff.2 ⟨hL0.le, by nlinarith⟩
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (r : ℝ) / L := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = 1 / Real.sqrt L := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = 1 / (L : ℝ) := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hl0 : 0 ≤ l := by rw [hl]; positivity
  have hls : l ≤ s := by
    rw [hl, hs]
    exact one_div_le_one_div_of_le hsq hsqL
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = M ^ (2 * d + 3) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (K + B) ^ 2 := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = 1 + D ^ 2 := ⟨_, rfl⟩
  have hE1 : 1 ≤ E := by rw [hE]; linarith [sq_nonneg D]
  have hMP : M ≤ P := by
    rw [hP]
    simpa using pow_le_pow_right₀ hM (show 1 ≤ 2 * d + 3 by omega)
  have hM2P : M ^ (2 * d) ≤ P := by rw [hP]; exact pow_le_pow_right₀ hM (by omega)
  have hM3P : M ^ 3 ≤ P := by rw [hP]; exact pow_le_pow_right₀ hM (by omega)
  have hP0 : 0 ≤ P := hM0.trans hMP
  have hQe : Q = K ^ 2 + 2 * (B * K) + B ^ 2 := by rw [hQ]; ring
  have hBK : B * K ≤ Q := by
    rw [hQe]; linarith [mul_nonneg hB hK, sq_nonneg K, sq_nonneg B]
  have hK2 : K ^ 2 ≤ Q := by rw [hQe]; linarith [mul_nonneg hB hK, sq_nonneg B]
  have hB2 : B ^ 2 ≤ Q := by rw [hQe]; linarith [mul_nonneg hB hK, sq_nonneg K]
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  have hE0 : 0 ≤ E := by linarith
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = E * P * Q := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = x + s + Cr := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have hxX : x ≤ X := by rw [hX]; linarith
  have hsX : s ≤ X := by rw [hX]; linarith
  -- the factors `M^k (B K)`, `M^k K²`... are at most `W`
  have hPQ : P * Q ≤ W := by
    rw [hW]
    have := mul_le_mul_of_nonneg_right hE1 (mul_nonneg hP0 hQ0)
    linarith
  have hf1 : M * (B * K) ≤ W :=
    (mul_le_mul hMP hBK (mul_nonneg hB hK) hP0).trans hPQ
  have hf2 : M ^ (2 * d) * (B * K) ≤ W :=
    (mul_le_mul hM2P hBK (mul_nonneg hB hK) hP0).trans hPQ
  -- the four terms
  have t1 : Ca * M * (B * K) / Real.sqrt L ≤ Ca * W * X := by
    calc Ca * M * (B * K) / Real.sqrt L = Ca * (M * (B * K)) * s := by rw [hs]; ring
      _ ≤ Ca * W * X := mul_le_mul (mul_le_mul_of_nonneg_left hf1 hCa) hsX hs0
        (mul_nonneg hCa hW0)
  have t2 : Cc * M ^ (2 * d) * B * K * r / L ≤ Cc * W * X := by
    calc Cc * M ^ (2 * d) * B * K * r / L = Cc * (M ^ (2 * d) * (B * K)) * x := by
          rw [hx]; ring
      _ ≤ Cc * W * X := mul_le_mul (mul_le_mul_of_nonneg_left hf2 hCc) hxX hx0
        (mul_nonneg hCc hW0)
  have hY3 : (K ^ 2 + K ^ 2) * r / L + K ^ 2 * Cr ≤ 2 * Q * X := by
    have e1 : (K ^ 2 + K ^ 2) * r / L = (K ^ 2 + K ^ 2) * x := by rw [hx]; ring
    have h1 : K ^ 2 * x ≤ Q * x := mul_le_mul_of_nonneg_right hK2 hx0
    have h2 : K ^ 2 * Cr ≤ Q * Cr := mul_le_mul_of_nonneg_right hK2 hCr
    have h3 : Q * (x + Cr) ≤ Q * X := mul_le_mul_of_nonneg_left (by rw [hX]; linarith) hQ0
    have h4 : 0 ≤ Q * Cr := mul_nonneg hQ0 hCr
    rw [e1]
    linarith
  have hY30 : 0 ≤ (K ^ 2 + K ^ 2) * r / L + K ^ 2 * Cr := by positivity
  have t3 : Ce * (1 + D ^ 2) * M * ((K ^ 2 + K ^ 2) * r / L + K ^ 2 * Cr) ≤ 2 * Ce * W * X := by
    rw [← hE]
    calc Ce * E * M * ((K ^ 2 + K ^ 2) * r / L + K ^ 2 * Cr)
        ≤ Ce * E * P * (2 * Q * X) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hMP (mul_nonneg hCe hE0)) hY3
            hY30 (mul_nonneg (mul_nonneg hCe hE0) hP0)
      _ = 2 * Ce * W * X := by rw [hW]; ring
  have hY4 : (K ^ 2 + K ^ 2) * r / L + K ^ 2 * Cr + B ^ 2 / L ≤ 2 * Q * X := by
    have e1 : (K ^ 2 + K ^ 2) * r / L = (K ^ 2 + K ^ 2) * x := by rw [hx]; ring
    have e2 : B ^ 2 / (L : ℝ) = B ^ 2 * l := by rw [hl]; ring
    have h1 : K ^ 2 * x ≤ Q * x := mul_le_mul_of_nonneg_right hK2 hx0
    have h2 : K ^ 2 * Cr ≤ Q * Cr := mul_le_mul_of_nonneg_right hK2 hCr
    have h3 : B ^ 2 * l ≤ Q * s := mul_le_mul hB2 hls hl0 hQ0
    have h4 : Q * x ≤ Q * X := mul_le_mul_of_nonneg_left hxX hQ0
    have h5 : Q * X = Q * x + Q * s + Q * Cr := by rw [hX]; ring
    rw [e1, e2]
    linarith
  have hY40 : 0 ≤ (K ^ 2 + K ^ 2) * r / L + K ^ 2 * Cr + B ^ 2 / L := by positivity
  have t4 : Cg * (1 + D ^ 2) * M ^ 3 *
      ((K ^ 2 + K ^ 2) * r / L + K ^ 2 * Cr + B ^ 2 / L) ≤ 2 * Cg * W * X := by
    rw [← hE]
    calc Cg * E * M ^ 3 * ((K ^ 2 + K ^ 2) * r / L + K ^ 2 * Cr + B ^ 2 / L)
        ≤ Cg * E * P * (2 * Q * X) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hM3P (mul_nonneg hCg hE0)) hY4
            hY40 (mul_nonneg (mul_nonneg hCg hE0) hP0)
      _ = 2 * Cg * W * X := by rw [hW]; ring
  have hfin : (2 * Ca + 2 * Cc + 2 * Ce + 2 * Cg) * (1 + D ^ 2) * M ^ (2 * d + 3) * (K + B) ^ 2 *
      ((r : ℝ) / L + 1 / Real.sqrt L + Cr) = (2 * Ca + 2 * Cc + 2 * Ce + 2 * Cg) * W * X := by
    rw [hW, hX, hx, hs, hE, hP, hQ]
    ring
  rw [hfin]
  linarith

variable {d : ℕ}

/-- **The expected bracket error for a fixed tile size** (`e:local-corrector`): there is `C(d)`
such that, under the moment bounds of order `1`, `2`, `2d` of `c^{±1}` and of order `2d` of `m`, the
second bound of (H3), tiles of side `2 ≤ r ≤ L` with coarse rate `C_r`, the homogenized discrete
solution `ū` of source `F` with `|ū|`, `L|∇ū|`, `L²|∇²ū| ≤ K` and `|F| ≤ B`, Dirichlet optimizers
measurable in `ω`, and `u_L` solving `L² L_c u_L = mF`, the bracket satisfies
`E |Q_L − ⟨F, ū⟩_L| ≤ C (1 + D²) M^{2d+3} (K + B)² (r/L + L^{−1/2} + C_r)`
(`abs_bracket_sub_le_and_energy_le`, then the fluctuation pairing, the corrector pairing, the energy
error and the gap majorant in expectation). -/
theorem exists_lintegral_abs_bracket_sub_le (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (c : Ω → Edge d → ℝ) (hc : ∀ ω e, 0 < c ω e), (∀ e, Measurable fun ω => c ω e) →
      ∀ (m : Ω → Site d → ℝ), (∀ ω x, 0 ≤ m ω x) → (∀ x, Measurable fun ω => m ω x) →
      ∀ M : ℝ, 1 ≤ M → MomentBound μ c M 1 → MomentBound μ c M 2 → MomentBound μ c M (2 * d) →
      (∀ x, ∫⁻ ω, ENNReal.ofReal (m ω x) ^ (2 * d : ℝ) ∂μ ≤ ENNReal.ofReal M ^ (2 * d : ℝ)) →
      (∀ (U : Finset (Site d)) (a : Site d → ℝ), (∀ x, x ∉ U → a x = 0) →
        eLpNorm (fun ω => ∑ x ∈ U, a x * (m ω x - 1)) 4 μ ≤
          ENNReal.ofReal (M * Real.sqrt (kernelForm U a))) →
      ∀ (D : ℝ), 0 ≤ D → ∀ (L r : ℕ), 2 ≤ r → r ≤ L → ∀ Cr : ℝ, 0 ≤ Cr →
      (∀ y ∈ tileIndex d L r,
        ∫⁻ ω, ‖coarseA (c ω) (tileCorner r y) r (fun e _ => hc ω e) -
            D • (1 : Matrix (Fin d) (Fin d) ℝ)‖ₑ ∂μ +
          ∫⁻ ω, ‖coarseB (c ω) (tileCorner r y) r (fun e _ => hc ω e) -
            D⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)‖ₑ ∂μ ≤ ENNReal.ofReal Cr) →
      ∀ (ū F : Site d → ℝ), (∀ x, x ∉ openBox d L → ū x = 0) →
      (∀ x ∈ openBox d L,
        (L : ℝ) ^ 2 * D * ∑ i, (2 * ū x - ū (x + unit i) - ū (x - unit i)) = F x) →
      ∀ (K B : ℝ), 0 ≤ K → 0 ≤ B → (∀ x, |ū x| ≤ K) →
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
      ∫⁻ ω, ENNReal.ofReal |(L : ℝ) ^ (-((d : ℝ) + 2)) * ∑ x ∈ openBox d L, ∑ z ∈ openBox d L,
            m ω x * F x * dirichletGreen (c ω) (openBox d L) x z * (m ω z * F z) -
          ((L : ℝ) ^ d)⁻¹ * ∑ x ∈ openBox d L, F x * ū x| ∂μ ≤
        ENNReal.ofReal (C * (1 + D ^ 2) * M ^ (2 * d + 3) * (K + B) ^ 2 *
          ((r : ℝ) / L + 1 / Real.sqrt L + Cr)) := by
  obtain ⟨Ca, hCa, ha⟩ := exists_lintegral_abs_fluct_pairing_le hd
  obtain ⟨Cc, hCc, hco⟩ := exists_lintegral_abs_corrector_source_le hd
  obtain ⟨Ce, hCe, hen⟩ := exists_lintegral_abs_trial_energy_sub_le (d := d)
  obtain ⟨Cg, hCg, hgp⟩ := exists_lintegral_gapMajorant_le hd
  refine ⟨2 * Ca + 2 * Cc + 2 * Ce + 2 * Cg, by positivity, ?_⟩
  intro Ω _ μ _ c hc hcm m hm0 hmm M hM hmom1 hmom2 hmom2d hmM hH3 D hD L r hr hrL Cr hCr hrate
    ū F hū0 hū K B hK hB hūK hgrad hsd hF uN uD hpair hmeasD uL huL0 huL
  have hr1 : 1 ≤ r := by omega
  have hL1 : 1 ≤ L := by omega
  have hM0 : 0 ≤ M := by linarith
  -- the four expectations
  have hfl := ha μ m hmm M hM0 hH3 L (fun x => F x * ū x) (B * K) (mul_nonneg hB hK)
    (fun x => by
      rw [abs_mul]
      exact mul_le_mul (hF x) (hūK x) (abs_nonneg _) hB)
  have hcr := hco μ c hc hcm m hm0 hmm M hM hmom2d hmM D L r hr1 hrL ū K hgrad uN uD hpair F B
    hB hF
  have hex := hen μ c hc hcm M hM hmom1 D hD L r hr1 hrL Cr hCr hrate ū K K hK hgrad hsd uN uD
    hpair
  have hgap := hgp μ c hc hcm m hmm M hM hmom1 hmom2 hH3 D L r hr hrL Cr hCr hrate ū K K hK hgrad
    hsd F B hB hF
  refine (lintegral_ofReal_le_sum_mul_add_of_le μ (Finset.univ : Finset (Fin 3)) _ _
    ![fun ω => |((L : ℝ) ^ d)⁻¹ * ∑ x ∈ openBox d L, (m ω x - 1) * (F x * ū x)|,
      fun ω => |((L : ℝ) ^ d)⁻¹ * ∑ x ∈ openBox d L,
        m ω x * F x * (trialFunction L r ū (uD ω) x - ū x)|,
      fun ω => gapMajorant (c ω) (hc ω) D L r ū (greenFlow L (fun x => (m ω x - 1) * F x))]
    ![2, 2, 1] ![?b1, ?b2, ?b3] 1 _ (fun i _ => by fin_cases i <;> norm_num) ?hB (by norm_num)
    (by positivity) ?hGm (fun ω => ?hF) ?hG hex).trans (ENNReal.ofReal_le_ofReal ?hfinal)
  case hG =>
    intro i _
    fin_cases i
    exacts [hfl, hcr, hgap]
  case hB =>
    intro i _
    fin_cases i <;> simp <;> positivity
  case hGm =>
    intro i _
    fin_cases i
    · exact (measurable_const.mul (Finset.measurable_sum _ fun x _ =>
        ((hmm x).sub_const 1).mul_const _)).abs
    · exact (measurable_const.mul (Finset.measurable_sum _ fun x _ =>
        ((hmm x).mul_const _).mul
          ((measurable_trialFunction_apply L r ū uD hmeasD x).sub_const _))).abs
    · exact measurable_gapMajorant c hc hcm m hmm D L r ū F
  case hF =>
    have h := (abs_bracket_sub_le_and_energy_le hd (c ω) (hc ω) (m ω) F D L r hL1 hr1 ū (uN ω)
      (uD ω) (hpair ω) hū0 hū (uL ω) (huL0 ω) (huL ω)).1
    simp only [Fin.sum_univ_three, Matrix.cons_val]
    linarith
  case hfinal =>
    simp only [Fin.sum_univ_three, Matrix.cons_val]
    linarith [bracket_mean_sum_le_const_mul_pow (D := D) d L r hCa hCc hCe hCg hM hK hB hCr hL1]

end LatticeHC

end
