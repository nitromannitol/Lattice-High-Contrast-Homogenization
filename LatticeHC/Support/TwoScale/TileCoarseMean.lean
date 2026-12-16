import LatticeHC.Support.TwoScale.MomentTerms
import LatticeHC.Support.TwoScale.TrialPair
import LatticeHC.Support.WeakNorm.DeviationMean

/-!
# The expected tile term of the duality gap

Step 3 of the proof of `e:general-dirichlet` and `e:general-bracket`: if `|ξ_y|² ≤ K` on every tile
and `E‖A_y − D‖ + E‖B_y − D⁻¹‖ ≤ C_r`, then
`E Σ_y (ξ_y·(A_y − D)ξ_y + D² ξ_y·(B_y − D⁻¹)ξ_y) ≤ #tiles · K(1 + D²) C_r`, since
`ξ·Zξ ≤ ‖Z‖ |ξ|²`.
-/

open LatticeProb Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- **From a pointwise bound by `Σ_y K Z_y` to an expectation bound.** If `F ≤ Σ_{y ∈ s} K Z_y`
pointwise with `K ≥ 0`, and the `Z_y ≥ 0` are measurable with `E Z_y ≤ C_r` for every `y ∈ s`,
then `E F ≤ #s · K C_r`. -/
theorem lintegral_ofReal_le_card_mul_of_le_sum {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Finset ι) (F : Ω → ℝ) (Z : ι → Ω → ℝ) {K Cr : ℝ} (hK : 0 ≤ K)
    (hZ0 : ∀ y ∈ s, ∀ ω, 0 ≤ Z y ω) (hZm : ∀ y ∈ s, Measurable fun ω => ENNReal.ofReal (Z y ω))
    (hpt : ∀ ω, F ω ≤ ∑ y ∈ s, K * Z y ω)
    (hrate : ∀ y ∈ s, ∫⁻ ω, ENNReal.ofReal (Z y ω) ∂μ ≤ ENNReal.ofReal Cr) :
    ∫⁻ ω, ENNReal.ofReal (F ω) ∂μ ≤ ENNReal.ofReal (s.card * K * Cr) := by
  have hZm' : ∀ y ∈ s, Measurable (Z y) := fun y hy => by
    simpa only [ENNReal.toReal_ofReal (hZ0 y hy _)] using (hZm y hy).ennreal_toReal
  have hmax : ENNReal.ofReal (max Cr 0) = ENNReal.ofReal Cr := by
    simp
  refine (lintegral_ofReal_le_sum_mul_add_of_le μ s F (fun _ => 0) Z (fun _ => K)
    (fun _ => max Cr 0) 0 0 (fun _ _ => hK) (fun _ _ => le_max_right _ _) le_rfl le_rfl hZm'
    (fun ω => by simpa only [zero_mul, add_zero] using hpt ω)
    (fun y hy => hmax ▸ hrate y hy) (by simp)).trans_eq ?_
  simp only [Finset.sum_const, nsmul_eq_mul, mul_zero, add_zero]
  rw [← mul_assoc, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ s.card * K),
    ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ s.card * K), hmax]

/-- **The expected quadratic terms of a finite family of random matrices.** If `ξ y · ξ y ≤ K`
and the operator norms of the random matrices `P y`, `Q y` satisfy
`E ‖P y‖ + E ‖Q y‖ ≤ C_r` for every `y ∈ s`, then
`E Σ_y (ξ_y·P_y ξ_y + D² ξ_y·Q_y ξ_y) ≤ #s · K (1 + D²) C_r`, since `ξ·Zξ ≤ ‖Z‖ |ξ|²`. -/
theorem lintegral_ofReal_sum_quadratic_le {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (s : Finset ι) (ξ : ι → Fin d → ℝ)
    (P Q : ι → Ω → Matrix (Fin d) (Fin d) ℝ) (D K Cr : ℝ) (hK : 0 ≤ K)
    (hξ : ∀ y ∈ s, ξ y ⬝ᵥ ξ y ≤ K)
    (hPm : ∀ y ∈ s, Measurable fun ω => ‖P y ω‖ₑ)
    (hQm : ∀ y ∈ s, Measurable fun ω => ‖Q y ω‖ₑ)
    (hrate : ∀ y ∈ s, ∫⁻ ω, ‖P y ω‖ₑ ∂μ + ∫⁻ ω, ‖Q y ω‖ₑ ∂μ ≤ ENNReal.ofReal Cr) :
    ∫⁻ ω, ENNReal.ofReal (∑ y ∈ s,
        (ξ y ⬝ᵥ (P y ω *ᵥ ξ y) + D ^ 2 * (ξ y ⬝ᵥ (Q y ω *ᵥ ξ y)))) ∂μ ≤
      ENNReal.ofReal (s.card * K * (1 + D ^ 2) * Cr) := by
  have hKD : 0 ≤ K * (1 + D ^ 2) := by positivity
  have hterm : ∀ y ∈ s, ∀ ω, ξ y ⬝ᵥ (P y ω *ᵥ ξ y) + D ^ 2 * (ξ y ⬝ᵥ (Q y ω *ᵥ ξ y)) ≤
      K * (1 + D ^ 2) * (‖P y ω‖ + ‖Q y ω‖) := by
    intro y hy ω
    have h1 := (le_abs_self _).trans (abs_dotProduct_mulVec_le_opNorm (P y ω) (ξ y))
    have h2 := (le_abs_self _).trans (abs_dotProduct_mulVec_le_opNorm (Q y ω) (ξ y))
    have h3 := mul_le_mul_of_nonneg_left (hξ y hy) (norm_nonneg (P y ω))
    have h4 := mul_le_mul_of_nonneg_left (hξ y hy) (norm_nonneg (Q y ω))
    have h5 := mul_le_mul_of_nonneg_left (h2.trans h4) (sq_nonneg D)
    have h6 := mul_nonneg (mul_nonneg hK (sq_nonneg D)) (norm_nonneg (P y ω))
    have h7 := mul_nonneg hK (norm_nonneg (Q y ω))
    nlinarith
  have hZe : ∀ y ω, ENNReal.ofReal (‖P y ω‖ + ‖Q y ω‖) = ‖P y ω‖ₑ + ‖Q y ω‖ₑ := fun y ω => by
    rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), ofReal_norm, ofReal_norm]
  refine (lintegral_ofReal_le_card_mul_of_le_sum μ s (fun ω => ∑ y ∈ s,
    (ξ y ⬝ᵥ (P y ω *ᵥ ξ y) + D ^ 2 * (ξ y ⬝ᵥ (Q y ω *ᵥ ξ y)))) (fun y ω => ‖P y ω‖ + ‖Q y ω‖)
    (Cr := Cr) hKD (fun y _ ω => add_nonneg (norm_nonneg _) (norm_nonneg _)) (fun y hy => ?_)
    (fun ω => Finset.sum_le_sum fun y hy => hterm y hy ω) (fun y hy => ?_)).trans_eq ?_
  · simp only [hZe]
    exact (hPm y hy).add (hQm y hy)
  · simp only [hZe]
    rw [lintegral_add_left (hPm y hy)]
    exact hrate y hy
  · congr 1
    ring

/-- **The expected tile term of the duality gap** (Step 3 of the proof of `e:general-dirichlet` and
`e:general-bracket`): if `|ξ_y|² ≤ K` for every tile and the coarse matrices of every tile satisfy
`E‖A_y − D‖ + E‖B_y − D⁻¹‖ ≤ C_r`, then
`E Σ_y (ξ_y·(A_y − D)ξ_y + D² ξ_y·(B_y − D⁻¹)ξ_y) ≤ #tiles · K (1 + D²) C_r`, since
`ξ·Zξ ≤ ‖Z‖ |ξ|²` in the operator norm. -/
theorem lintegral_tile_coarse_term_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (c : Ω → Edge d → ℝ) (hc : ∀ ω e, 0 < c ω e)
    (hcm : ∀ e, Measurable fun ω => c ω e) (D : ℝ) (L r : ℕ)
    (ξ : (Fin d → ℕ) → Fin d → ℝ) (K Cr : ℝ) (hK : 0 ≤ K)
    (hξ : ∀ y ∈ tileIndex d L r, ξ y ⬝ᵥ ξ y ≤ K)
    (hrate : ∀ y ∈ tileIndex d L r,
      ∫⁻ ω, ‖coarseA (c ω) (tileCorner r y) r (fun e _ => hc ω e) -
          D • (1 : Matrix (Fin d) (Fin d) ℝ)‖ₑ ∂μ +
        ∫⁻ ω, ‖coarseB (c ω) (tileCorner r y) r (fun e _ => hc ω e) -
          D⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)‖ₑ ∂μ ≤ ENNReal.ofReal Cr) :
    ∫⁻ ω, ENNReal.ofReal (∑ y ∈ tileIndex d L r,
        (ξ y ⬝ᵥ ((coarseA (c ω) (tileCorner r y) r (fun e _ => hc ω e) -
            D • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ ξ y) +
          D ^ 2 * (ξ y ⬝ᵥ ((coarseB (c ω) (tileCorner r y) r (fun e _ => hc ω e) -
            D⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ ξ y)))) ∂μ ≤
      ENNReal.ofReal ((tileIndex d L r).card * K * (1 + D ^ 2) * Cr) := by
  classical
  have h1 : Continuous fun P : (Fin d → Fin d → ℝ) × (Fin d → Fin d → ℝ) =>
      (Matrix.of P.1 : Matrix (Fin d) (Fin d) ℝ) := continuous_fst
  have h2 : Continuous fun P : (Fin d → Fin d → ℝ) × (Fin d → Fin d → ℝ) =>
      (Matrix.of P.2 : Matrix (Fin d) (Fin d) ℝ) := continuous_snd
  have hm : ∀ (G : (Fin d → Fin d → ℝ) × (Fin d → Fin d → ℝ) → ENNReal), Measurable G →
      ∀ y, Measurable fun ω => G (coarseA (c ω) (tileCorner r y) r (fun e _ => hc ω e),
        coarseB (c ω) (tileCorner r y) r (fun e _ => hc ω e)) := fun G hG y =>
    measurable_comp_coarse_pair hcm hc _ _ hG
  refine lintegral_ofReal_sum_quadratic_le μ (tileIndex d L r) ξ
    (fun y ω => coarseA (c ω) (tileCorner r y) r (fun e _ => hc ω e) -
      D • (1 : Matrix (Fin d) (Fin d) ℝ))
    (fun y ω => coarseB (c ω) (tileCorner r y) r (fun e _ => hc ω e) -
      D⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) D K Cr hK hξ ?_ ?_ hrate
  · intro y _
    exact hm (fun P => ‖(Matrix.of P.1 : Matrix (Fin d) (Fin d) ℝ) -
      D • (1 : Matrix (Fin d) (Fin d) ℝ)‖ₑ)
      ((h1.sub continuous_const).enorm.measurable) y
  · intro y _
    exact hm (fun P => ‖(Matrix.of P.2 : Matrix (Fin d) (Fin d) ℝ) -
      D⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)‖ₑ)
      ((h2.sub continuous_const).enorm.measurable) y

end LatticeHC

end
