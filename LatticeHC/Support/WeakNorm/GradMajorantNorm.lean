import LatticeHC.Support.WeakNorm.FluxMajorantMean
import LatticeHC.Support.WeakNorm.GradMajorantMean
import LatticeHC.Support.WeakNorm.Maximal
import LatticeHC.Support.WeakNorm.PolyConst

/-!
# The expected gradient majorant for normalized means

If the scalar means lie in `[1/2, 2]` from a scale `n₀ > log₃ R` on, then `E G' ≤ C_d Σ_{k=n₀}^n
3^{−(n−k)/2}(v_k + δ_k − δ_n) + C M^P 3^{−(n−n₀)/2}` with `C_d`, `C`, `P` depending on `d` only.
-/

open LatticeProb Matrix Finset MeasureTheory

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- The crude constants of the scales below `n₀` (the deviation bound with `v_k` bounded by
`2 (2 (dM)² + 2M²)`, the bounded gap `D ≤ M` and the crude maximal bound `Cx M² (1 + 4)`) are
at most `(16 (d² + 1) + 4 + 20 Cx) M^P` for `P ≥ 6`. -/
theorem grad_normalized_crude_constant_le_pow {d M Cx : ℝ} {P : ℕ} (hM : 1 ≤ M) (hCx : 0 ≤ Cx)
    (hP : 6 ≤ P) :
    4 * M ^ 2 * (2 * (2 * (d * M) ^ 2 + 2 * M ^ 2)) + 4 * M ^ 6 + 4 * (Cx * M ^ 2 * (1 + 4)) ≤
      (16 * (d ^ 2 + 1) + 4 + 20 * Cx) * M ^ P := by
  have h2 : M ^ 2 ≤ M ^ P := pow_le_pow_right₀ hM (by omega)
  have h4 : M ^ 4 ≤ M ^ P := pow_le_pow_right₀ hM (by omega)
  have h6 : M ^ 6 ≤ M ^ P := pow_le_pow_right₀ hM hP
  calc 4 * M ^ 2 * (2 * (2 * (d * M) ^ 2 + 2 * M ^ 2)) + 4 * M ^ 6 + 4 * (Cx * M ^ 2 * (1 + 4))
      = 16 * (d ^ 2 + 1) * M ^ 4 + 4 * M ^ 6 + 20 * Cx * M ^ 2 := by ring
    _ ≤ 16 * (d ^ 2 + 1) * M ^ P + 4 * M ^ P + 20 * Cx * M ^ P := by gcongr
    _ = _ := by ring

/-- The fluctuation constants of the scales from `n₀` on, `4 Cc (M (1 + 4) (1 + 2))^{P'}`, are at
most `4 Cc 15^{P'} M^P` for `P' ≤ P`. -/
theorem grad_normalized_conc_constant_le_pow {Cc M : ℝ} {P' P : ℕ} (hCc : 0 ≤ Cc) (hM : 1 ≤ M)
    (hP : P' ≤ P) :
    4 * (Cc * (M * (1 + 4) * (1 + 2)) ^ P') ≤ 4 * Cc * 15 ^ P' * M ^ P := by
  have h : M ^ P' ≤ M ^ P := pow_le_pow_right₀ hM hP
  calc 4 * (Cc * (M * (1 + 4) * (1 + 2)) ^ P') = 4 * Cc * 15 ^ P' * M ^ P' := by
        rw [show M * (1 + 4) * (1 + 2) = 15 * M by ring, mul_pow]
        ring
    _ ≤ 4 * Cc * 15 ^ P' * M ^ P := by gcongr

/-- **The expected gradient majorant for normalized means**: if the scalar means lie in `[1/2, 2]`
from the scale `n₀ > log₃ R` on, then `E G' ≤ C_d Σ_{k=n₀}^n 3^{−(n−k)/2}(v_k + δ_k − δ_n) + C M^P
3^{−(n−n₀)/2}`, with `C_d`, `C`, `P` depending on `d` only: the proof of
`exists_lintegral_gradMajorant_le` with `ℓ = n₀`, where the leading coefficients now use the bounds
`[1/2, 2]` on the means instead of `[M⁻¹, M]`. -/
theorem exists_lintegral_gradMajorant_le_normalized {d : ℕ} (hd : 2 ≤ d) :
    ∃ Cd C : ℝ, ∃ P : ℕ, 0 ≤ Cd ∧ 0 ≤ C ∧ ∀ M : ℝ, 2 ≤ M → ∀ R : ℝ, 0 ≤ R →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (c : Ω → Edge d → ℝ) (hc : ∀ ω e, 0 < c ω e), (∀ e, Measurable fun ω => c ω e) →
        IsFiniteRangeLaw d M R μ c → ∀ a b : ℕ → ℝ,
        (∀ n i j, ∫ ω, triadicA c hc n ω i j ∂μ = a n * (1 : Matrix (Fin d) (Fin d) ℝ) i j ∧
          ∫ ω, triadicB c hc n ω i j ∂μ = b n * (1 : Matrix (Fin d) (Fin d) ℝ) i j) →
        ∀ (n₀ n : ℕ), R < (3 : ℝ) ^ n₀ → n₀ ≤ n →
        (∀ k, n₀ ≤ k → 1 / 2 ≤ a k ∧ a k ≤ 2 ∧ 1 / 2 ≤ b k ∧ b k ≤ 2) →
        ∀ p : Fin d → ℝ, p ⬝ᵥ p = 1 →
        ∫⁻ ω, ENNReal.ofReal (gradMajorant (c ω) (hc ω) n p ((b n)⁻¹ • p)) ∂μ ≤
          ENNReal.ofReal Cd * (∑ k ∈ Finset.Icc n₀ n,
              ENNReal.ofReal ((3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - k)))) *
                (coarseDeviation μ c hc a b k + ENNReal.ofReal (a k - (b k)⁻¹ - (a n - (b n)⁻¹)))) +
            ENNReal.ofReal (C * M ^ P * (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - n₀)))) := by
  have hd1 : 1 ≤ d := by omega
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  obtain ⟨Ct, hCt0, hCt⟩ := exists_lintegral_tail_le_poly.{u_1} (d := d)
  obtain ⟨Cx, hCx0, hCx⟩ := exists_lintegral_maxTrace_mul_jDefect_le_poly.{u_1} (d := d)
  obtain ⟨Cc, Pc, hCc0, hCc⟩ :=
    exists_lintegral_maxTrace_mul_jDefect_le_conc_poly.{u_1} (d := d)
  set E₁ : ℝ := 4 * Cc * 15 ^ Pc with hE₁
  set E₂ : ℝ := 16 * ((d : ℝ) ^ 2 + 1) + 4 + 20 * Cx with hE₂
  set G : ℝ := (1 - (3 : ℝ) ^ (-(1 / 4 : ℝ)))⁻¹ with hG
  have hE₁0 : 0 ≤ E₁ := by positivity
  have hE₂0 : 0 ≤ E₂ := by positivity
  have hG0 : 0 ≤ G := by
    have : (3 : ℝ) ^ (-(1 / 4 : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    rw [hG]
    exact inv_nonneg.2 (by linarith)
  refine ⟨4 * 2 ^ 2 + 4 * 2 ^ 5 * (1 + (d : ℝ)), (E₁ + E₂) * G + 5 * Ct, Pc + 6,
    by positivity, by positivity, ?_⟩
  intro M hM R hR Ω _ μ _ c hc hcm hlaw a b hab n₀ n hRn hn₀n hmeans p hp
  have hM1 : 1 ≤ M := by linarith
  have hM0 : 0 < M := by linarith
  have hP64 : (64 : ℝ) ≤ momentExp d := le_momentExp d
  obtain ⟨Cj, hCj0, hCj⟩ := exists_jDefect_moments.{u_1} (d := d) M 4 hM1 (by norm_num)
  set C₂ : ℝ := (E₁ + E₂) * M ^ (Pc + 6) with hC₂
  have hC₂0 : 0 ≤ C₂ := by positivity
  have hmom1 : MomentBound μ c M 1 := momentBound_of_isFiniteRangeLaw hcm hlaw (by norm_num)
    (by linarith)
  have hmom2 : MomentBound μ c M 2 := momentBound_of_isFiniteRangeLaw hcm hlaw (by norm_num)
    (by linarith)
  have hmomr : MomentBound μ c M (2 * ((d : ℝ) + 1)) :=
    momentBound_of_isFiniteRangeLaw hcm hlaw (by positivity)
      (mul_add_one_le_momentExp (by norm_num) d)
  have hmom4 : MomentBound μ c M (4 * ((d : ℝ) + 1)) :=
    momentBound_of_isFiniteRangeLaw hcm hlaw (by positivity)
      (mul_add_one_le_momentExp (by norm_num) d)
  obtain ⟨hbound, hant, hantb⟩ :=
      scalar_means_bounds_and_antitone_of_eq_mul_one hd1 hM0 μ c hc hcm hlaw a b hab
  have hbd : ∀ k, |a k| ≤ M ∧ |b k| ≤ M := by
    intro k
    obtain ⟨h1, h2, h3, h4, -⟩ := hbound k
    have hM' : 0 < M⁻¹ := inv_pos.2 hM0
    exact ⟨abs_le.2 ⟨by linarith, h2⟩, abs_le.2 ⟨by linarith, h4⟩⟩
  have hbd₀ : |a n₀| ≤ 2 ∧ |b n₀| ≤ 2 := by
    obtain ⟨h1, h2, h3, h4⟩ := hmeans n₀ le_rfl
    exact ⟨abs_le.2 ⟨by linarith, h2⟩, abs_le.2 ⟨by linarith, h4⟩⟩
  have hp1 : p ⬝ᵥ p ≤ 1 := hp.le
  have hq : ((b n)⁻¹ • p) ⬝ᵥ ((b n)⁻¹ • p) = (b n)⁻¹ * (b n)⁻¹ := by
    rw [smul_dotProduct, dotProduct_smul, hp, smul_eq_mul, smul_eq_mul, mul_one]
  have hbn_half : (2 : ℝ)⁻¹ ≤ b n := by
    have := (hmeans n hn₀n).2.2.1
    rwa [← one_div]
  have hq4 : ((b n)⁻¹ • p) ⬝ᵥ ((b n)⁻¹ • p) ≤ 4 := by
    rw [hq]
    have hbn0 : 0 < b n := lt_of_lt_of_le (by norm_num) hbn_half
    have h2 : (b n)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hbn0 (by norm_num)]
      exact hbn_half
    have h0 : 0 ≤ (b n)⁻¹ := inv_nonneg.2 hbn0.le
    calc (b n)⁻¹ * (b n)⁻¹ ≤ 2 * 2 := mul_le_mul h2 h2 h0 (by norm_num)
      _ = 4 := by norm_num
  have htail := ((hCt M 4 hM1 (by norm_num) μ c hc hcm hmom2 hmomr n p ((b n)⁻¹ • p) hp1
      hq4).1).trans
    (ENNReal.ofReal_le_ofReal (div_sqrt_pow_le_mul_rpow n n₀ (by positivity)))
  have hk : ∀ k ∈ range (n + 1), ENNReal.ofReal (((3 : ℝ) ^ (n - k))⁻¹) *
        (2 * ∫⁻ ω, ENNReal.ofReal (((triadicIndex d (n - k)).card : ℝ)⁻¹ *
            ∑ y ∈ triadicIndex d (n - k),
              (coarseB (c ω) (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc ω e) *ᵥ
                  ((b n)⁻¹ • p) - p) ⬝ᵥ
                (coarseB (c ω) (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc ω e) *ᵥ
                  ((b n)⁻¹ • p) - p)) ∂μ +
          4 * ∫⁻ ω, ENNReal.ofReal (maxTraceB (c ω) (hc ω) n k *
            jDefect (c ω) (hc ω) n k p ((b n)⁻¹ • p)) ∂μ) ≤
      (if n₀ ≤ k then ENNReal.ofReal ((4 * 2 ^ 2 + 4 * 2 ^ 5 * (1 + (d : ℝ))) *
          (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - k)))) *
        (coarseDeviation μ c hc a b k + ENNReal.ofReal (a k - (b k)⁻¹ - (a n - (b n)⁻¹)))
        else 0) +
        ENNReal.ofReal (C₂ * (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - n₀))) *
          (3 : ℝ) ^ (-((1 / 4 : ℝ) * ((n - k : ℕ) : ℝ)))) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hdev := (lintegral_avg_deviation_le hc hcm hlaw.1 a b (n := n) (k := k) p hp).1
    by_cases hℓk : n₀ ≤ k
    · rw [if_pos hℓk]
      obtain ⟨hak1, hak2, hbk1, hbk2⟩ := hmeans k hℓk
      obtain ⟨han1, han2, hbn1, hbn2⟩ := hmeans n hn₀n
      have hmj := (hCc M 4 2 hM1 (by norm_num) (by norm_num) μ c hc hcm hlaw.1 hlaw.2.2.1
        hmom2 hmom4 a b hab n k n₀ p ((b n)⁻¹ • p) hbd₀ hRn hℓk hkn hp1 hq4).1
      obtain ⟨hint, hmean, -⟩ := hCj μ c hc hcm hlaw.1 hmom1 hmom2 a b hab n k p
        ((b n)⁻¹ • p) hkn hp1 hq4
      have hjd : ∫⁻ ω, ENNReal.ofReal (jDefect (c ω) (hc ω) n k p ((b n)⁻¹ • p)) ∂μ ≤
          ENNReal.ofReal (((a k - a n) * 1 + (b k - b n) * ((b n)⁻¹ * (b n)⁻¹)) / 2) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hint
          (Filter.Eventually.of_forall fun ω => jDefect_nonneg (c ω) (hc ω) hkn _ _), hmean,
          hp, hq]
      have hCc' : 0 ≤ Cc * (M * (1 + 4) * (1 + 2)) ^ Pc := by positivity
      have hC₂' : 4 * (Cc * (M * (1 + 4) * (1 + 2)) ^ Pc) ≤ C₂ :=
        (grad_normalized_conc_constant_le_pow hCc0 hM1 (Nat.le_add_right Pc 6)).trans
          (by
            rw [hC₂]
            exact mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      exact summand_le_target_conc (M := 2) hd hℓk hkn (by norm_num) hCc' hC₂' hbn_half
        (hantb hkn) hbk2 (hant hkn) le_rfl hdev hjd hmj
    · rw [if_neg hℓk, zero_add]
      have hkℓ : k < n₀ := not_le.1 hℓk
      obtain ⟨hak1, hak2, hbk1, hbk2, hδk1, hδk2⟩ := hbound k
      obtain ⟨han1, han2, hbn1, hbn2, hδn1, hδn2⟩ := hbound n
      have hmj := (hCx M 4 hM1 (by norm_num) μ c hc hcm hmom2 hmom4 n k p ((b n)⁻¹ • p) hkn
        hp1 hq4).1
      have hv := coarseDeviation_le hc hcm hmom2 (fun k => (hbd k).1) (fun k => (hbd k).2) k
      have hCx' : 0 ≤ Cx * M ^ 2 * (1 + 4) := by positivity
      have hCv0 : 0 ≤ 2 * (2 * ((d : ℝ) * M) ^ 2 + 2 * M ^ 2) := by positivity
      have hC₂' : 4 * M ^ 2 * (2 * (2 * ((d : ℝ) * M) ^ 2 + 2 * M ^ 2)) + 4 * M ^ 6 +
          4 * (Cx * M ^ 2 * (1 + 4)) ≤ C₂ :=
        (grad_normalized_crude_constant_le_pow (P := Pc + 6) hM1 hCx0 (by omega)).trans
          (by
            rw [hC₂]
            exact mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      exact summand_le_target_crude hkℓ hn₀n hM1 hCx' hCv0 hC₂' hbn1 (hantb hkn) hbk2
        (hant hkn) (by linarith) le_rfl hdev hv hmj
  refine (lintegral_gradMajorant_le_sum hc hcm n p ((b n)⁻¹ • p)).trans ?_
  refine (add_le_add (sum_summand_le_target (n := n) (ℓ := n₀)
    (C₁ := 4 * 2 ^ 2 + 4 * 2 ^ 5 * (1 + (d : ℝ))) (C₂ := C₂)
    (V := fun k => coarseDeviation μ c hc a b k +
      ENNReal.ofReal (a k - (b k)⁻¹ - (a n - (b n)⁻¹))) (by positivity) hC₂0 hk) htail).trans ?_
  have hw : (0 : ℝ) ≤ (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - n₀))) :=
    Real.rpow_nonneg (by norm_num) _
  rw [add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)
  have hM2 : M ^ 2 ≤ M ^ (Pc + 6) := pow_le_pow_right₀ hM1 (by omega)
  have h5 : Ct * M ^ 2 * (1 + 4) ≤ 5 * Ct * M ^ (Pc + 6) := by
    have := mul_le_mul_of_nonneg_left hM2 hCt0
    linarith
  rw [hC₂]
  calc (E₁ + E₂) * M ^ (Pc + 6) * G * (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - n₀))) +
        Ct * M ^ 2 * (1 + 4) * (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - n₀)))
      = (E₁ + E₂) * G * M ^ (Pc + 6) * (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - n₀))) +
        (Ct * M ^ 2 * (1 + 4)) * (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - n₀))) := by ring
    _ ≤ (E₁ + E₂) * G * M ^ (Pc + 6) * (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - n₀))) +
        (5 * Ct * M ^ (Pc + 6)) * (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - n₀))) := by gcongr
    _ = _ := by ring

end LatticeHC

end
