import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.MeasureTheory.Integral.Average

/-!
# A strict Jensen inequality for the inverse

If a random variable `X` on a probability space is almost surely at least `ε > 0`, integrable, and
not almost surely constant, then `(E X)⁻¹ < E (X⁻¹)`, equivalently `E X · E (X⁻¹) > 1`.

This is the probabilistic half of the proof that the gap `δ_n = a_n − b_n⁻¹` of the two-point
witness is positive: with `X = A_ii` and `B_ii ≥ X⁻¹` pointwise, one has
`b_n ≥ E X⁻¹ > (E X)⁻¹ = a_n⁻¹`.

The proof is Mathlib's `StrictConvexOn.ae_eq_const_or_map_average_lt` applied to `x ↦ x⁻¹`, which
is strictly convex on `[ε, ∞)`.
-/

namespace LatticeHC

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- `x ↦ x⁻¹` is strictly convex on `[ε, ∞)` for `ε > 0`. -/
theorem strictConvexOn_inv_Ici {ε : ℝ} (hε : 0 < ε) :
    StrictConvexOn ℝ (Set.Ici ε) fun x : ℝ => x⁻¹ := by
  have h := (strictConvexOn_zpow (m := -1) (by norm_num) (by norm_num)).subset
    (Set.Ici_subset_Ioi.2 hε) (convex_Ici ε)
  simpa only [zpow_neg_one] using h

/-- The inverse of an almost surely bounded-below integrable variable is integrable. -/
theorem integrable_inv_of_ae_le {X : Ω → ℝ} {ε : ℝ} (hε : 0 < ε) (hX : ∀ᵐ ω ∂μ, ε ≤ X ω)
    (hXi : Integrable X μ) : Integrable (fun ω => (X ω)⁻¹) μ := by
  refine Integrable.mono' (integrable_const ε⁻¹)
    hXi.aestronglyMeasurable.aemeasurable.inv.aestronglyMeasurable ?_
  filter_upwards [hX] with ω h
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hε.trans_le h))]
  exact inv_anti₀ hε h

/-- The mean of an almost surely bounded-below variable is at least the bound. -/
theorem le_integral_of_ae_le {X : Ω → ℝ} {ε : ℝ} (hX : ∀ᵐ ω ∂μ, ε ≤ X ω)
    (hXi : Integrable X μ) : ε ≤ ∫ ω, X ω ∂μ := by
  calc ε = ∫ _, ε ∂μ := by simp
    _ ≤ ∫ ω, X ω ∂μ := integral_mono_ae (integrable_const _) hXi hX

/-- **Strict Jensen for the inverse**: for `X ≥ ε > 0` a.s., integrable and not a.s. constant,
`(E X)⁻¹ < E (X⁻¹)`. -/
theorem inv_integral_lt_integral_inv {X : Ω → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hX : ∀ᵐ ω ∂μ, ε ≤ X ω) (hXi : Integrable X μ) (hnc : ∀ r : ℝ, ¬ (X =ᵐ[μ] fun _ => r)) :
    (∫ ω, X ω ∂μ)⁻¹ < ∫ ω, (X ω)⁻¹ ∂μ := by
  have hfs : ∀ᵐ ω ∂μ, X ω ∈ Set.Ici ε := hX
  have hgc : ContinuousOn (fun x : ℝ => x⁻¹) (Set.Ici ε) :=
    continuousOn_inv₀.mono fun x hx => ne_of_gt (hε.trans_le hx)
  rcases (strictConvexOn_inv_Ici hε).ae_eq_const_or_map_average_lt hgc isClosed_Ici hfs hXi
      (integrable_inv_of_ae_le hε hX hXi) with h | h
  · exact absurd h (hnc _)
  · simpa only [average_eq_integral] using h

/-- Equivalently, `E X · E (X⁻¹) > 1`. -/
theorem one_lt_integral_mul_integral_inv {X : Ω → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hX : ∀ᵐ ω ∂μ, ε ≤ X ω) (hXi : Integrable X μ) (hnc : ∀ r : ℝ, ¬ (X =ᵐ[μ] fun _ => r)) :
    1 < (∫ ω, X ω ∂μ) * ∫ ω, (X ω)⁻¹ ∂μ := by
  have ha : 0 < ∫ ω, X ω ∂μ := hε.trans_le (le_integral_of_ae_le hX hXi)
  exact (inv_lt_iff_one_lt_mul₀' ha).1 (inv_integral_lt_integral_inv hε hX hXi hnc)

end LatticeHC
