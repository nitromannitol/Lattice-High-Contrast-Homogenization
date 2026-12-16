import LatticeHC.Support.AppendixA.CoarseDuality

/-!
# The product of the scalar means is at least one

If the means of the coarse-grained matrices on a cube are scalar, `E A_□ = a Id` and
`E B_□ = b Id` with `b > 0`, then `a b ≥ 1`. Take expectations in the duality
`2 p · q ≤ p · A_□ p + q · B_□ q` with `q = p/b` (proof of `p:finite-range` (i)).
-/

namespace LatticeHC

open MeasureTheory Matrix LatticeProb

variable {d : ℕ}

/-- `E A_□ = a Id`, `E B_□ = b Id` and `b > 0` give `a b ≥ 1`. -/
theorem one_le_mul_of_coarse_means (hd : 1 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (c : Ω → Edge d → ℝ) (hc : ∀ ω e, 0 < c ω e)
    (z : Site d) {L : ℕ} (hL : 1 ≤ L) (a b : ℝ) (hb : 0 < b)
    (hAi : ∀ i j, Integrable (fun ω => coarseA (c ω) z L (fun e _ => hc ω e) i j) μ)
    (hBi : ∀ i j, Integrable (fun ω => coarseB (c ω) z L (fun e _ => hc ω e) i j) μ)
    (hA : ∀ i j, ∫ ω, coarseA (c ω) z L (fun e _ => hc ω e) i j ∂μ =
      a * (1 : Matrix (Fin d) (Fin d) ℝ) i j)
    (hB : ∀ i j, ∫ ω, coarseB (c ω) z L (fun e _ => hc ω e) i j ∂μ =
      b * (1 : Matrix (Fin d) (Fin d) ℝ) i j) :
    1 ≤ a * b := by
  classical
  let i₀ : Fin d := ⟨0, hd⟩
  let p : Fin d → ℝ := Pi.single i₀ 1
  let q : Fin d → ℝ := b⁻¹ • p
  have hpq : p ⬝ᵥ q = b⁻¹ := by
    simp only [q, p, smul_eq_mul, dotProduct_smul, single_dotProduct, Pi.single_eq_same,
      mul_one]
  have hpt : ∀ ω, 2 * b⁻¹ ≤
      coarseA (c ω) z L (fun e _ => hc ω e) i₀ i₀ +
        (b⁻¹ * b⁻¹) * coarseB (c ω) z L (fun e _ => hc ω e) i₀ i₀ := by
    intro ω
    have h := two_mul_dotProduct_le_coarse (c ω) z hL (fun e _ => hc ω e) p q
    have hAc : p ⬝ᵥ (coarseA (c ω) z L (fun e _ => hc ω e) *ᵥ p) =
        coarseA (c ω) z L (fun e _ => hc ω e) i₀ i₀ := by
      simp only [p, mulVec_single_one, single_dotProduct, one_mul, col_apply]
    have hBc : q ⬝ᵥ (coarseB (c ω) z L (fun e _ => hc ω e) *ᵥ q) =
        (b⁻¹ * b⁻¹) * coarseB (c ω) z L (fun e _ => hc ω e) i₀ i₀ := by
      simp only [q, p, smul_eq_mul, mulVec_smul, mulVec_single_one, single_dotProduct,
        dotProduct_smul, smul_dotProduct, col_apply, one_mul]
      ring
    rw [hpq, hAc, hBc] at h
    exact h
  have hAint : ∫ ω, coarseA (c ω) z L (fun e _ => hc ω e) i₀ i₀ ∂μ = a := by
    rw [hA i₀ i₀, Matrix.one_apply_eq, mul_one]
  have hBint : ∫ ω, (b⁻¹ * b⁻¹) * coarseB (c ω) z L (fun e _ => hc ω e) i₀ i₀ ∂μ =
      (b⁻¹ * b⁻¹) * b := by
    rw [integral_const_mul, hB i₀ i₀, Matrix.one_apply_eq, mul_one]
  have hg : Integrable (fun ω => coarseA (c ω) z L (fun e _ => hc ω e) i₀ i₀ +
      (b⁻¹ * b⁻¹) * coarseB (c ω) z L (fun e _ => hc ω e) i₀ i₀) μ :=
    (hAi i₀ i₀).add ((hBi i₀ i₀).const_mul (b⁻¹ * b⁻¹))
  have hint : (∫ _ : Ω, (2 * b⁻¹ : ℝ) ∂μ) ≤
      ∫ ω, (coarseA (c ω) z L (fun e _ => hc ω e) i₀ i₀ +
        (b⁻¹ * b⁻¹) * coarseB (c ω) z L (fun e _ => hc ω e) i₀ i₀) ∂μ :=
    integral_mono (integrable_const (2 * b⁻¹)) hg hpt
  rw [integral_const, probReal_univ, one_smul] at hint
  rw [integral_add (hAi i₀ i₀) ((hBi i₀ i₀).const_mul (b⁻¹ * b⁻¹))] at hint
  rw [hAint, hBint] at hint
  have hbne : b ≠ 0 := ne_of_gt hb
  have hbsq : (b⁻¹ * b⁻¹) * b = b⁻¹ := by
    rw [mul_assoc, inv_mul_cancel₀ hbne, mul_one]
  rw [hbsq] at hint
  have hle : b⁻¹ ≤ a := by linarith
  calc (1 : ℝ) = b⁻¹ * b := (inv_mul_cancel₀ hbne).symm
    _ ≤ a * b := mul_le_mul_of_nonneg_right hle hb.le

end LatticeHC
