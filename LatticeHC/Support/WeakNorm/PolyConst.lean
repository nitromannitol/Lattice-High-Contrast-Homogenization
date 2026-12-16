import LatticeHC.Support.WeakNorm.JDefect
import LatticeHC.Support.WeakNorm.Maximal
import LatticeHC.Support.WeakNorm.TailMean

/-!
# Polynomial constants of the tail and the crude maximal bound

The tail bound and the crude maximal bound hold with the explicit constant `C_d M²(1 + Q)`,
`C_d` depending on `d` only, as needed to absorb `M`-dependent constants by the gap
`n₁ − n₀ = ⌈C₁ log(2 + M)⌉`.
-/

open LatticeProb Matrix Finset MeasureTheory
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- The tail constant `K M (dM + Q dM + (1 + Q)) / s` is at most `K (d + 1) M² (1 + Q) / s`,
for `K` the root `(d 2^d)^{1/(2(d+1))}` and any nonnegative scale `s`. -/
theorem tail_constant_le_poly {M Q : ℝ} (hM : 1 ≤ M) (hQ : 0 ≤ Q) {s : ℝ} (hs : 0 ≤ s) :
    ((d : ℝ) * 2 ^ d) ^ (1 / (2 * ((d : ℝ) + 1))) * M * (d * M + Q * (d * M) + (1 + Q)) / s ≤
      ((d : ℝ) * 2 ^ d) ^ (1 / (2 * ((d : ℝ) + 1))) * ((d : ℝ) + 1) * M ^ 2 * (1 + Q) / s := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hK : 0 ≤ ((d : ℝ) * 2 ^ d) ^ (1 / (2 * ((d : ℝ) + 1))) := by positivity
  refine div_le_div_of_nonneg_right ?_ hs
  have h : d * M + Q * (d * M) + (1 + Q) ≤ ((d : ℝ) + 1) * M * (1 + Q) := by
    nlinarith [mul_nonneg hd hQ, mul_nonneg hQ (sub_nonneg.2 hM), mul_nonneg hd (sub_nonneg.2 hM),
      mul_nonneg (mul_nonneg hd hQ) (sub_nonneg.2 hM)]
  calc _ ≤ ((d : ℝ) * 2 ^ d) ^ (1 / (2 * ((d : ℝ) + 1))) * M * (((d : ℝ) + 1) * M * (1 + Q)) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

/-- The crude maximal constant `d (dM) (dM + Q dM + (1 + Q))` is at most `d² (d + 1) M² (1 + Q)`. -/
theorem maximal_constant_le_poly {M Q : ℝ} (hM : 1 ≤ M) (hQ : 0 ≤ Q) :
    (d : ℝ) * (d * M) * (d * M + Q * (d * M) + (1 + Q)) ≤
      (d : ℝ) ^ 2 * ((d : ℝ) + 1) * M ^ 2 * (1 + Q) := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h : d * M + Q * (d * M) + (1 + Q) ≤ ((d : ℝ) + 1) * M * (1 + Q) := by
    nlinarith [mul_nonneg hd hQ, mul_nonneg hQ (sub_nonneg.2 hM), mul_nonneg hd (sub_nonneg.2 hM),
      mul_nonneg (mul_nonneg hd hQ) (sub_nonneg.2 hM)]
  calc _ ≤ (d : ℝ) * (d * M) * (((d : ℝ) + 1) * M * (1 + Q)) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

/-- **The tail with a polynomial constant**: `exists_lintegral_tail_le` with the constant
`C_d M²(1 + Q)`, `C_d` depending on `d` only (its proof produces
`(d2^d)^{1/(2(d+1))} M (dM + Q dM + 1 + Q)`). -/
theorem exists_lintegral_tail_le_poly :
    ∃ Cd : ℝ, 0 ≤ Cd ∧ ∀ M Q : ℝ, 1 ≤ M → 0 ≤ Q →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (c : Ω → Edge d → ℝ) (hc : ∀ ω e, 0 < c ω e), (∀ e, Measurable fun ω => c ω e) →
      MomentBound μ c M 2 → MomentBound μ c M (2 * ((d : ℝ) + 1)) →
      ∀ (n : ℕ) (p q : Fin d → ℝ), p ⬝ᵥ p ≤ 1 → q ⬝ᵥ q ≤ Q →
      ∫⁻ ω, ENNReal.ofReal
          (((edgesOf (0 : Site d) (3 ^ n)).sup fun e => (c ω e)⁻¹.toNNReal : NNReal) *
            (2 * jValue (c ω) 0 (3 ^ n) (fun e _ => hc ω e) p q) / (3 : ℝ) ^ n) ∂μ ≤
          ENNReal.ofReal (Cd * M ^ 2 * (1 + Q) / Real.sqrt 3 ^ n) ∧
        ∫⁻ ω, ENNReal.ofReal
          (((edgesOf (0 : Site d) (3 ^ n)).sup fun e => (c ω e).toNNReal : NNReal) *
            (2 * jValue (c ω) 0 (3 ^ n) (fun e _ => hc ω e) p q) / (3 : ℝ) ^ n) ∂μ ≤
          ENNReal.ofReal (Cd * M ^ 2 * (1 + Q) / Real.sqrt 3 ^ n) := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  refine ⟨((d : ℝ) * 2 ^ d) ^ (1 / (2 * ((d : ℝ) + 1))) * ((d : ℝ) + 1), by positivity, ?_⟩
  intro M Q hM hQ Ω _ μ _ c hc hcm hmom2 hmomr n p q hp hq
  have hle := tail_constant_le_poly (d := d) hM hQ (s := Real.sqrt 3 ^ n) (by positivity)
  constructor
  · refine le_trans ?_ (ENNReal.ofReal_le_ofReal hle)
    refine lintegral_sup_mul_jValue_le μ hM hQ hc hcm hmom2 (h := fun ω e => (c ω e)⁻¹)
      (fun e => (hcm e).inv) (fun e => ?_) n p q hp hq
    refine le_of_eq_of_le (lintegral_congr fun ω => ?_) (hmomr e).2
    rw [ENNReal.ofReal_inv_of_pos (hc ω e), ENNReal.inv_rpow, ENNReal.rpow_neg]
  · exact le_trans (lintegral_sup_mul_jValue_le μ hM hQ hc hcm hmom2 (h := c) hcm
      (fun e => (hmomr e).1) n p q hp hq) (ENNReal.ofReal_le_ofReal hle)

/-- **The crude maximal bound with the constant spelled out**: the proof of
`exists_lintegral_maxTrace_mul_jDefect_le` with the constant `d (dM) (dM + Q dM + (1 + Q))`. -/
theorem lintegral_maxTrace_mul_jDefect_le_explicit {M Q : ℝ} (hM : 1 ≤ M) (hQ : 0 ≤ Q)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (c : Ω → Edge d → ℝ) (hc : ∀ ω e, 0 < c ω e) (hcm : ∀ e, Measurable fun ω => c ω e)
    (hm2 : MomentBound μ c M 2) (hmr : MomentBound μ c M (4 * ((d : ℝ) + 1)))
    (n k : ℕ) (p q : Fin d → ℝ) (hkn : k ≤ n) (hp : p ⬝ᵥ p ≤ 1) (hq : q ⬝ᵥ q ≤ Q) :
    ∫⁻ ω, ENNReal.ofReal (maxTraceB (c ω) (hc ω) n k * jDefect (c ω) (hc ω) n k p q) ∂μ ≤
        ENNReal.ofReal ((d : ℝ) * (d * M) * (d * M + Q * (d * M) + (1 + Q)) *
          (3 : ℝ) ^ ((d : ℝ) * ((n - k : ℕ) : ℝ) / (4 * ((d : ℝ) + 1)))) ∧
      ∫⁻ ω, ENNReal.ofReal (maxTraceA (c ω) (hc ω) n k * jDefect (c ω) (hc ω) n k p q) ∂μ ≤
        ENNReal.ofReal ((d : ℝ) * (d * M) * (d * M + Q * (d * M) + (1 + Q)) *
          (3 : ℝ) ^ ((d : ℝ) * ((n - k : ℕ) : ℝ) / (4 * ((d : ℝ) + 1)))) := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hM0 : 0 ≤ M := by linarith
  set Cj : ℝ := (d * M + Q * (d * M) + (1 + Q)) ^ 2 with hCj
  have hsq : Real.sqrt Cj = d * M + Q * (d * M) + (1 + Q) :=
    Real.sqrt_sq (by positivity)
  have hr : (2 : ℝ) ≤ 4 * ((d : ℝ) + 1) := by linarith
  have hr1 : (1 : ℝ) ≤ 4 * ((d : ℝ) + 1) := by linarith
  have hjm := measurable_jDefect hcm hc n k p q
  have hj0 := fun ω => jDefect_nonneg (c ω) (hc ω) hkn p q
  have hCj2 := lintegral_sq_jDefect_le hM hQ hc hcm hm2 hkn p q hp hq
  have hK : ∀ y, ∫⁻ ω, ENNReal.ofReal ‖coarseB (c ω) (triadicCorner 0 k y) (3 ^ k)
      (fun e _ => hc ω e)‖ ^ (4 * ((d : ℝ) + 1)) ∂μ ≤
        ENNReal.ofReal ((d * M) ^ (4 * ((d : ℝ) + 1))) := fun y => by
    rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith)]
    exact (lintegral_norm_coarse_pow_le hc hcm hmr hr1 _ (Nat.one_le_pow _ _ (by norm_num))).2
  have hKA : ∀ y, ∫⁻ ω, ENNReal.ofReal ‖coarseA (c ω) (triadicCorner 0 k y) (3 ^ k)
      (fun e _ => hc ω e)‖ ^ (4 * ((d : ℝ) + 1)) ∂μ ≤
        ENNReal.ofReal ((d * M) ^ (4 * ((d : ℝ) + 1))) := fun y => by
    rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith)]
    exact (lintegral_norm_coarse_pow_le hc hcm hmr hr1 _ (Nat.one_le_pow _ _ (by norm_num))).1
  have hfin : ENNReal.ofReal (d * (((triadicIndex d (n - k)).card : ℝ) *
      (d * M) ^ (4 * ((d : ℝ) + 1))) ^ (1 / (4 * ((d : ℝ) + 1))) * Real.sqrt Cj) =
      ENNReal.ofReal ((d : ℝ) * (d * M) * (d * M + Q * (d * M) + (1 + Q)) *
        (3 : ℝ) ^ ((d : ℝ) * ((n - k : ℕ) : ℝ) / (4 * ((d : ℝ) + 1)))) := by
    rw [card_mul_rpow_rpow_inv_eq _ (by positivity) (by linarith), hsq]
    congr 1
    ring
  constructor
  · have h := lintegral_mul_le_of_le_add_mul_sup (μ := μ)
      (mt := fun ω => maxTraceB (c ω) (hc ω) n k) hjm hj0 (triadicIndex d (n - k))
      (h := fun ω y => ‖coarseB (c ω) (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc ω e)‖)
      (fun y => (measurable_norm_coarse hc hcm _ _).2) (a := 0) (D := d) le_rfl hd
      (fun ω => maxTraceB_le_mul_sup_norm (c ω) (hc ω) n k) hr (by positivity) (by positivity)
      hK hCj2
    rw [ENNReal.ofReal_zero, zero_mul, zero_add, hfin] at h
    exact h
  · have h := lintegral_mul_le_of_le_add_mul_sup (μ := μ)
      (mt := fun ω => maxTraceA (c ω) (hc ω) n k) hjm hj0 (triadicIndex d (n - k))
      (h := fun ω y => ‖coarseA (c ω) (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc ω e)‖)
      (fun y => (measurable_norm_coarse hc hcm _ _).1) (a := 0) (D := d) le_rfl hd
      (fun ω => maxTraceA_le_mul_sup_norm (c ω) (hc ω) n k) hr (by positivity) (by positivity)
      hKA hCj2
    rw [ENNReal.ofReal_zero, zero_mul, zero_add, hfin] at h
    exact h

/-- **The crude maximal bound with a polynomial constant**: the crude bound of
`exists_lintegral_maxTrace_mul_jDefect_le` with the constant `C_d M²(1 + Q)` (its proof produces
`d (dM) (dM + Q dM + 1 + Q)`). -/
theorem exists_lintegral_maxTrace_mul_jDefect_le_poly :
    ∃ Cd : ℝ, 0 ≤ Cd ∧ ∀ M Q : ℝ, 1 ≤ M → 0 ≤ Q →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (c : Ω → Edge d → ℝ) (hc : ∀ ω e, 0 < c ω e), (∀ e, Measurable fun ω => c ω e) →
      MomentBound μ c M 2 →
      MomentBound μ c M (4 * ((d : ℝ) + 1)) → ∀ (n k : ℕ) (p q : Fin d → ℝ), k ≤ n →
      p ⬝ᵥ p ≤ 1 → q ⬝ᵥ q ≤ Q →
      ∫⁻ ω, ENNReal.ofReal (maxTraceB (c ω) (hc ω) n k * jDefect (c ω) (hc ω) n k p q) ∂μ ≤
          ENNReal.ofReal (Cd * M ^ 2 * (1 + Q) *
            (3 : ℝ) ^ ((d : ℝ) * ((n - k : ℕ) : ℝ) / (4 * ((d : ℝ) + 1)))) ∧
        ∫⁻ ω, ENNReal.ofReal (maxTraceA (c ω) (hc ω) n k * jDefect (c ω) (hc ω) n k p q) ∂μ ≤
          ENNReal.ofReal (Cd * M ^ 2 * (1 + Q) *
            (3 : ℝ) ^ ((d : ℝ) * ((n - k : ℕ) : ℝ) / (4 * ((d : ℝ) + 1)))) := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  refine ⟨(d : ℝ) ^ 2 * ((d : ℝ) + 1), by positivity, ?_⟩
  intro M Q hM hQ Ω _ μ _ c hc hcm hm2 hmr n k p q hkn hp hq
  have hle := maximal_constant_le_poly (d := d) hM hQ
  have hmul : (d : ℝ) * (d * M) * (d * M + Q * (d * M) + (1 + Q)) *
      (3 : ℝ) ^ ((d : ℝ) * ((n - k : ℕ) : ℝ) / (4 * ((d : ℝ) + 1))) ≤
      (d : ℝ) ^ 2 * ((d : ℝ) + 1) * M ^ 2 * (1 + Q) *
        (3 : ℝ) ^ ((d : ℝ) * ((n - k : ℕ) : ℝ) / (4 * ((d : ℝ) + 1))) :=
    mul_le_mul_of_nonneg_right hle (by positivity)
  obtain ⟨h1, h2⟩ := lintegral_maxTrace_mul_jDefect_le_explicit hM hQ μ c hc hcm hm2 hmr n k p q
    hkn hp hq
  exact ⟨h1.trans (ENNReal.ofReal_le_ofReal hmul), h2.trans (ENNReal.ofReal_le_ofReal hmul)⟩

end LatticeHC

end
