import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Hölder's inequality with two majorants

In the proof of `e:general-dirichlet` and `e:general-bracket`: if `Z ≤ G₁` and `Z ≤ G₂`
pointwise, then
`∫ Λ Z ≤ (∫ Λ⁶)^{1/6} (∫ G₂²)^{1/6} (∫ G₁)^{2/3}`, even when `Z` is not measurable.
-/

open MeasureTheory

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- A quantity bounded by two majorants is bounded by the weighted geometric mean:
`z ≤ g₁` and `z ≤ g₂` give `z ≤ g₁^{2/3} g₂^{1/3}`. -/
theorem le_rpow_mul_rpow_of_le_of_le {z g₁ g₂ : ENNReal} (h₁ : z ≤ g₁) (h₂ : z ≤ g₂) :
    z ≤ g₁ ^ (2 / 3 : ℝ) * g₂ ^ (1 / 3 : ℝ) := by
  calc z = z ^ (2 / 3 : ℝ) * z ^ (1 / 3 : ℝ) := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
        norm_num
    _ ≤ g₁ ^ (2 / 3 : ℝ) * g₂ ^ (1 / 3 : ℝ) :=
        mul_le_mul' (ENNReal.rpow_le_rpow h₁ (by norm_num)) (ENNReal.rpow_le_rpow h₂ (by norm_num))

/-- Hölder's inequality with exponents `(5/4, 5)` for the pair `G₁^{4/5}`, `G₂^{2/5}`:
`∫ G₁^{4/5} G₂^{2/5} ≤ (∫ G₁)^{4/5} (∫ G₂²)^{1/5}`. -/
theorem lintegral_rpow_mul_rpow_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (G₁ G₂ : Ω → ENNReal) (h₁ : AEMeasurable G₁ μ) (h₂ : AEMeasurable G₂ μ) :
    ∫⁻ ω, G₁ ω ^ (4 / 5 : ℝ) * G₂ ω ^ (2 / 5 : ℝ) ∂μ ≤
      (∫⁻ ω, G₁ ω ∂μ) ^ (4 / 5 : ℝ) * (∫⁻ ω, G₂ ω ^ (2 : ℝ) ∂μ) ^ (1 / 5 : ℝ) := by
  have hpq : Real.HolderConjugate (5 / 4 : ℝ) (5 : ℝ) :=
    ⟨by norm_num, by norm_num, by norm_num⟩
  have key := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq (f := fun ω => G₁ ω ^ (4 / 5 : ℝ))
    (g := fun ω => G₂ ω ^ (2 / 5 : ℝ)) (h₁.pow_const _) (h₂.pow_const _)
  have e₁ : ∀ ω, (G₁ ω ^ (4 / 5 : ℝ)) ^ (5 / 4 : ℝ) = G₁ ω := fun ω => by
    rw [← ENNReal.rpow_mul]; norm_num
  have e₂ : ∀ ω, (G₂ ω ^ (2 / 5 : ℝ)) ^ (5 : ℝ) = G₂ ω ^ (2 : ℝ) := fun ω => by
    rw [← ENNReal.rpow_mul]; norm_num
  simp only [Pi.mul_apply, e₁, e₂] at key
  have c₁ : (1 / (5 / 4 : ℝ)) = 4 / 5 := by norm_num
  have c₂ : (1 / (5 : ℝ)) = 1 / 5 := rfl
  rw [c₁] at key
  exact key

/-- **Hölder's inequality with two majorants** (the proof of `e:general-dirichlet` and
`e:general-bracket`): if `Z ≤ G₁` and `Z ≤ G₂` pointwise (`Z` need not be measurable), then
`∫ Λ Z ≤ (∫ Λ⁶)^{1/6} (∫ G₂²)^{1/6} (∫ G₁)^{2/3}`: `Z ≤ G₁^{2/3} G₂^{1/3}`, Hölder with exponents
`(6, 6/5)`, then with `(5, 5/4)` for `∫ G₂^{2/5} G₁^{4/5}`. -/
theorem lintegral_mul_le_of_le_of_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Λ G₁ G₂ Z : Ω → ENNReal) (hΛ : AEMeasurable Λ μ) (h₁ : AEMeasurable G₁ μ)
    (h₂ : AEMeasurable G₂ μ) (hZ₁ : ∀ ω, Z ω ≤ G₁ ω) (hZ₂ : ∀ ω, Z ω ≤ G₂ ω) :
    ∫⁻ ω, Λ ω * Z ω ∂μ ≤
      (∫⁻ ω, Λ ω ^ (6 : ℝ) ∂μ) ^ (1 / 6 : ℝ) * (∫⁻ ω, G₂ ω ^ (2 : ℝ) ∂μ) ^ (1 / 6 : ℝ) *
        (∫⁻ ω, G₁ ω ∂μ) ^ (2 / 3 : ℝ) := by
  have hpq : Real.HolderConjugate (6 : ℝ) (6 / 5 : ℝ) :=
    ⟨by norm_num, by norm_num, by norm_num⟩
  have step1 : ∫⁻ ω, Λ ω * Z ω ∂μ ≤ ∫⁻ ω, Λ ω * (G₁ ω ^ (2 / 3 : ℝ) * G₂ ω ^ (1 / 3 : ℝ)) ∂μ :=
    lintegral_mono fun ω =>
      mul_le_mul' le_rfl (le_rpow_mul_rpow_of_le_of_le (hZ₁ ω) (hZ₂ ω))
  have hH : AEMeasurable (fun ω => G₁ ω ^ (2 / 3 : ℝ) * G₂ ω ^ (1 / 3 : ℝ)) μ :=
    (h₁.pow_const _).mul (h₂.pow_const _)
  have step2 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hΛ hH
  simp only [Pi.mul_apply] at step2
  have e : ∀ ω, (G₁ ω ^ (2 / 3 : ℝ) * G₂ ω ^ (1 / 3 : ℝ)) ^ (6 / 5 : ℝ) =
      G₁ ω ^ (4 / 5 : ℝ) * G₂ ω ^ (2 / 5 : ℝ) := fun ω => by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
    norm_num
  simp only [e] at step2
  have step3 := lintegral_rpow_mul_rpow_le μ G₁ G₂ h₁ h₂
  have step4 := ENNReal.rpow_le_rpow step3 (z := 1 / (6 / 5 : ℝ)) (by norm_num)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at step4
  have c₁ : (4 / 5 : ℝ) * (1 / (6 / 5 : ℝ)) = 2 / 3 := by norm_num
  have c₂ : (1 / 5 : ℝ) * (1 / (6 / 5 : ℝ)) = 1 / 6 := by norm_num
  rw [c₁, c₂] at step4
  calc ∫⁻ ω, Λ ω * Z ω ∂μ
      ≤ _ := step1
    _ ≤ _ := step2
    _ ≤ (∫⁻ ω, Λ ω ^ (6 : ℝ) ∂μ) ^ (1 / 6 : ℝ) *
          ((∫⁻ ω, G₁ ω ∂μ) ^ (2 / 3 : ℝ) * (∫⁻ ω, G₂ ω ^ (2 : ℝ) ∂μ) ^ (1 / 6 : ℝ)) :=
        mul_le_mul' le_rfl step4
    _ = _ := by ring

end LatticeHC

end
