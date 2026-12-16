import LatticeHC.Support.WeakNorm.DeviationAbove
import LatticeHC.Support.WeakNorm.Maximal

/-!
# The coarse deviation above a scale, polynomial constants

For `k ≥ ℓ` and a law of range `R < 3^ℓ` with means bounded by `B₀` at `ℓ` and `k`,
`v_k ≤ C_d B₀² + C'_d (M(1 + B₀))² 3^{−d(k−ℓ)}`, with `C_d, C'_d` depending on `d` only.
-/

open LatticeProb Matrix Finset MeasureTheory
open scoped Matrix.Norms.L2Operator ENNReal NNReal

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- The `(2d+2)`-th root of the polynomial child-average constant
`C (x^{4(d+1)} + B₀^{2(2d+2)})` with `x = dM` is at most
`C^{1/(2d+2)} (d+1)² (M(1 + B₀))²`. -/
theorem childAvg_constant_root_le_poly {C M B₀ : ℝ} (hC : 0 ≤ C) (hM : 1 ≤ M) (hB₀ : 0 ≤ B₀) :
    (C * (((d : ℝ) * M) ^ (4 * ((d : ℝ) + 1)) + B₀ ^ (2 * (2 * d + 2)))) ^
        (1 / ((2 * d + 2 : ℕ) : ℝ)) ≤
      C ^ (1 / ((2 * d + 2 : ℕ) : ℝ)) * (((d : ℝ) + 1) ^ 2 * (M * (1 + B₀)) ^ 2) := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hM0 : 0 ≤ M := by linarith
  have hS : 0 ≤ ((d : ℝ) * M) ^ (4 * ((d : ℝ) + 1)) + B₀ ^ (2 * (2 * d + 2)) := by positivity
  have h1 := add_pow_rpow_inv_le_add (d := d) (mul_nonneg hd hM0) hB₀
  have h2 : (d : ℝ) * M + B₀ ≤ ((d : ℝ) + 1) * (M * (1 + B₀)) := by
    nlinarith [mul_nonneg hd hB₀, mul_nonneg hM0 hB₀, mul_nonneg hd (mul_nonneg hM0 hB₀),
      mul_nonneg hB₀ (sub_nonneg.2 hM)]
  have hexp : (1 / ((2 * d + 2 : ℕ) : ℝ)) = 2 * (1 / (4 * ((d : ℝ) + 1))) := by
    push_cast
    field_simp
    ring
  have hroot : (((d : ℝ) * M) ^ (4 * ((d : ℝ) + 1)) + B₀ ^ (2 * (2 * d + 2))) ^
      (1 / ((2 * d + 2 : ℕ) : ℝ)) ≤ (((d : ℝ) + 1) * (M * (1 + B₀))) ^ 2 := by
    rw [hexp, mul_comm (2 : ℝ), Real.rpow_mul hS, Real.rpow_two]
    exact pow_le_pow_left₀ (by positivity) (h1.trans h2) 2
  rw [Real.mul_rpow hC hS]
  calc _ ≤ C ^ (1 / ((2 * d + 2 : ℕ) : ℝ)) * (((d : ℝ) + 1) * (M * (1 + B₀))) ^ 2 := by
        gcongr
    _ = _ := by ring

/-- **The coarse deviation above a concentration scale, polynomial constants**: the bound
`v_k ≤ Cd₁ B₀² + Cd₂ (M (1 + B₀))^P 3^{−d(k−ℓ)}` with `Cd₁, Cd₂, P` depending on `d` only, from
`exists_lintegral_childAvg_sub_pow_le_poly`. -/
theorem exists_coarseDeviation_le_above_poly :
    ∃ Cd₁ Cd₂ : ℝ, ∃ P : ℕ, 0 ≤ Cd₁ ∧ 0 ≤ Cd₂ ∧ ∀ M B₀ : ℝ, 1 ≤ M → 0 ≤ B₀ →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (c : Ω → Edge d → ℝ) (hc : ∀ ω e, 0 < c ω e), (∀ e, Measurable fun ω => c ω e) →
        IsEdgeShiftStationary (μ.map c) → ∀ {R : ℝ}, FiniteRange R μ c →
        MomentBound μ c M (4 * ((d : ℝ) + 1)) → ∀ a b : ℕ → ℝ,
        (∀ n i j, ∫ ω, triadicA c hc n ω i j ∂μ = a n * (1 : Matrix (Fin d) (Fin d) ℝ) i j ∧
          ∫ ω, triadicB c hc n ω i j ∂μ = b n * (1 : Matrix (Fin d) (Fin d) ℝ) i j) →
        ∀ ℓ k : ℕ, R < (3 : ℝ) ^ ℓ → ℓ ≤ k → |a ℓ| ≤ B₀ → |b ℓ| ≤ B₀ → |a k| ≤ B₀ →
        |b k| ≤ B₀ →
        coarseDeviation μ c hc a b k ≤
          ENNReal.ofReal (Cd₁ * B₀ ^ 2 +
            Cd₂ * (M * (1 + B₀)) ^ P * (3 : ℝ) ^ (-((d : ℝ) * ((k - ℓ : ℕ) : ℝ)))) := by
  classical
  obtain ⟨C1, hC10, hC1⟩ := exists_lintegral_childAvg_sub_pow_le_poly.{u_1} (d := d)
  refine ⟨2 * ((d : ℝ) ^ 2 + 1) ^ 2,
    4 * (d : ℝ) ^ 4 * C1 ^ (1 / ((2 * d + 2 : ℕ) : ℝ)) * ((d : ℝ) + 1) ^ 2, 2, by positivity,
    by positivity, ?_⟩
  intro M B₀ hM hB₀ Ω _ μ _ c hc hcm hst R hfr hmr a b hab ℓ k hR hℓk haℓ hbℓ hak hbk
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hM0 : 0 ≤ M := by linarith
  have hr1 : (1 : ℝ) ≤ 4 * ((d : ℝ) + 1) := by linarith
  set Nm : ℝ := ((d : ℝ) * M) ^ (4 * ((d : ℝ) + 1)) with hNm
  have hNm0 : 0 ≤ Nm := by positivity
  set CK : ℝ := C1 * (Nm + B₀ ^ (2 * (2 * d + 2))) with hCKdef
  have hCK0 : 0 ≤ CK := by positivity
  have hCKroot : CK ^ (1 / ((2 * d + 2 : ℕ) : ℝ)) ≤
      C1 ^ (1 / ((2 * d + 2 : ℕ) : ℝ)) * (((d : ℝ) + 1) ^ 2 * (M * (1 + B₀)) ^ 2) :=
    childAvg_constant_root_le_poly hC10 hM hB₀
  have hXmB : ∀ i j, Measurable fun P : (Fin d → Fin d → ℝ) × (Fin d → Fin d → ℝ) =>
      (fun P => (P.2 : Matrix (Fin d) (Fin d) ℝ)) P i j := fun i j =>
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_snd)
  have hXmA : ∀ i j, Measurable fun P : (Fin d → Fin d → ℝ) × (Fin d → Fin d → ℝ) =>
      (fun P => (P.1 : Matrix (Fin d) (Fin d) ℝ)) P i j := fun i j =>
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_fst)
  have hnorm := lintegral_norm_coarse_pow_le hc hcm hmr hr1 (0 : Site d) (L := 3 ^ ℓ)
    (Nat.one_le_pow _ _ (by norm_num))
  rw [ENNReal.ofReal_rpow_of_nonneg (x := (d : ℝ) * M) (by positivity) (by linarith)] at hnorm
  simp only [rpow_four_mul_add_one_eq] at hnorm
  have hKB := hC1 Nm B₀ hNm0 hB₀ hc hcm hst hfr hR
    (X := fun P => (P.2 : Matrix (Fin d) (Fin d) ℝ)) hXmB hbℓ hnorm.2
    (fun i j => (hab ℓ i j).2) 0 k
  have hKA := hC1 Nm B₀ hNm0 hB₀ hc hcm hst hfr hR
    (X := fun P => (P.1 : Matrix (Fin d) (Fin d) ℝ)) hXmA haℓ hnorm.1
    (fun i j => (hab ℓ i j).1) 0 k
  set N : ℝ := (3 : ℝ) ^ (d * (k - ℓ)) with hN
  have hNpos : 0 < N := by positivity
  set K : ℝ := CK * (N⁻¹) ^ (2 * d + 2) with hK
  have hK0 : 0 ≤ K := by positivity
  have hKroot : K ^ (1 / ((2 * d + 2 : ℕ) : ℝ)) =
      CK ^ (1 / ((2 * d + 2 : ℕ) : ℝ)) * (3 : ℝ) ^ (-((d : ℝ) * ((k - ℓ : ℕ) : ℝ))) := by
    rw [hK, mul_inv_pow_rpow_one_div_eq hCK0 hNpos (by omega), hN, inv_three_pow_eq_rpow_neg]
  set TA : Ω → ℝ := fun ω => ‖((triadicIndex d (k - ℓ)).card : ℝ)⁻¹ •
    ∑ y ∈ triadicIndex d (k - ℓ), coarseA (c ω) (triadicCorner 0 ℓ y) (3 ^ ℓ)
      (fun e _ => hc ω e) - a ℓ • (1 : Matrix (Fin d) (Fin d) ℝ)‖ with hTA
  set TB : Ω → ℝ := fun ω => ‖((triadicIndex d (k - ℓ)).card : ℝ)⁻¹ •
    ∑ y ∈ triadicIndex d (k - ℓ), coarseB (c ω) (triadicCorner 0 ℓ y) (3 ^ ℓ)
      (fun e _ => hc ω e) - b ℓ • (1 : Matrix (Fin d) (Fin d) ℝ)‖ with hTB
  have hmA : Measurable TA := measurable_norm_childAvg_sub hc hcm hXmA 0 ℓ _ _ _
  have hmB : Measurable TB := measurable_norm_childAvg_sub hc hcm hXmB 0 ℓ _ _ _
  have hJA := lintegral_sq_le_of_lintegral_pow_le (μ := μ) (f := TA) hmA
    (fun ω => norm_nonneg _) (m := 2 * d + 2) (by omega) hK0 hKA
  have hJB := lintegral_sq_le_of_lintegral_pow_le (μ := μ) (f := TB) hmB
    (fun ω => norm_nonneg _) (m := 2 * d + 2) (by omega) hK0 hKB
  rw [hKroot] at hJA hJB
  have hpt : ∀ ω, ENNReal.ofReal (max ‖triadicA c hc k ω - a k • (1 : Matrix (Fin d) (Fin d) ℝ)‖
      ‖triadicB c hc k ω - b k • (1 : Matrix (Fin d) (Fin d) ℝ)‖) ^ 2 ≤
      ENNReal.ofReal (2 * ((d : ℝ) ^ 2 + 1) ^ 2 * B₀ ^ 2) + ENNReal.ofReal (2 * (d : ℝ) ^ 4) *
        (ENNReal.ofReal (TA ω) ^ 2 + ENNReal.ofReal (TB ω) ^ 2) := by
    intro ω
    have hmax : 0 ≤ max ‖triadicA c hc k ω - a k • (1 : Matrix (Fin d) (Fin d) ℝ)‖
        ‖triadicB c hc k ω - b k • (1 : Matrix (Fin d) (Fin d) ℝ)‖ :=
      le_max_of_le_left (norm_nonneg _)
    have h := sq_max_norm_sub_smul_one_le_of_trace (A := triadicA c hc k ω)
      (B := triadicB c hc k ω) (coarseA_spec (c ω) 0 (3 ^ k) fun e _ => hc ω e).1
      (fun p => coarseA_form_nonneg (c ω) 0 (3 ^ k) (fun e _ => hc ω e) p)
      (coarseB_spec (c ω) 0 (3 ^ k) fun e _ => hc ω e).1
      (fun p => coarseB_form_nonneg (c ω) 0 (3 ^ k) (fun e _ => hc ω e) p)
      (trace_coarse_le_childAvg (c ω) (hc ω) 0 hℓk (a ℓ)).2
      (trace_coarse_le_childAvg (c ω) (hc ω) 0 hℓk (b ℓ)).1 (norm_nonneg _) (norm_nonneg _)
      haℓ hbℓ hak hbk
    rw [← ENNReal.ofReal_pow hmax]
    calc _ ≤ ENNReal.ofReal (2 * ((d : ℝ) ^ 2 + 1) ^ 2 * B₀ ^ 2 +
          2 * (d : ℝ) ^ 4 * (TA ω ^ 2 + TB ω ^ 2)) := ENNReal.ofReal_le_ofReal h
      _ = _ := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (p := 2 * (d : ℝ) ^ 4) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _)]
  have hfA : Measurable fun ω => ENNReal.ofReal (TA ω) ^ 2 :=
    (ENNReal.measurable_ofReal.comp hmA).pow_const 2
  have hfB : Measurable fun ω => ENNReal.ofReal (TB ω) ^ 2 :=
    (ENNReal.measurable_ofReal.comp hmB).pow_const 2
  have hfAB : Measurable fun ω => ENNReal.ofReal (TA ω) ^ 2 + ENNReal.ofReal (TB ω) ^ 2 :=
    hfA.add hfB
  set T : ℝ := (3 : ℝ) ^ (-((d : ℝ) * ((k - ℓ : ℕ) : ℝ))) with hT
  have hT0 : 0 ≤ T := by positivity
  calc coarseDeviation μ c hc a b k
      ≤ ∫⁻ ω, (ENNReal.ofReal (2 * ((d : ℝ) ^ 2 + 1) ^ 2 * B₀ ^ 2) +
          ENNReal.ofReal (2 * (d : ℝ) ^ 4) *
            (ENNReal.ofReal (TA ω) ^ 2 + ENNReal.ofReal (TB ω) ^ 2)) ∂μ := lintegral_mono hpt
    _ = ENNReal.ofReal (2 * ((d : ℝ) ^ 2 + 1) ^ 2 * B₀ ^ 2) + ENNReal.ofReal (2 * (d : ℝ) ^ 4) *
          (∫⁻ ω, ENNReal.ofReal (TA ω) ^ 2 ∂μ + ∫⁻ ω, ENNReal.ofReal (TB ω) ^ 2 ∂μ) := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul _ hfAB, lintegral_add_left hfA]
    _ ≤ ENNReal.ofReal (2 * ((d : ℝ) ^ 2 + 1) ^ 2 * B₀ ^ 2) + ENNReal.ofReal (2 * (d : ℝ) ^ 4) *
          (ENNReal.ofReal (CK ^ (1 / ((2 * d + 2 : ℕ) : ℝ)) * T) +
            ENNReal.ofReal (CK ^ (1 / ((2 * d + 2 : ℕ) : ℝ)) * T)) := by
        gcongr
    _ = ENNReal.ofReal (2 * ((d : ℝ) ^ 2 + 1) ^ 2 * B₀ ^ 2 +
          4 * (d : ℝ) ^ 4 * (CK ^ (1 / ((2 * d + 2 : ℕ) : ℝ)) * T)) := by
        rw [← two_mul, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
            (by positivity)]
        congr 1
        ring
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h4 : 4 * (d : ℝ) ^ 4 * (CK ^ (1 / ((2 * d + 2 : ℕ) : ℝ)) * T) ≤
            4 * (d : ℝ) ^ 4 * (C1 ^ (1 / ((2 * d + 2 : ℕ) : ℝ)) *
              (((d : ℝ) + 1) ^ 2 * (M * (1 + B₀)) ^ 2) * T) := by
          gcongr
        calc _ ≤ 2 * ((d : ℝ) ^ 2 + 1) ^ 2 * B₀ ^ 2 + 4 * (d : ℝ) ^ 4 *
              (C1 ^ (1 / ((2 * d + 2 : ℕ) : ℝ)) * (((d : ℝ) + 1) ^ 2 * (M * (1 + B₀)) ^ 2) * T) :=
            by linarith
          _ = _ := by ring

end LatticeHC

end
