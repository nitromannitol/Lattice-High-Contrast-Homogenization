import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# The fair two-point law on `{2, 1/2}`

The one-edge law of a non-degenerate i.i.d. conductance field used as a non-vacuity witness is
the fair two-point law on `{2, 1/2}`. It is chosen so that the field is bounded above and below,
and its moments of `c` and `c⁻¹` are explicit.

We define the law, show that it is a probability measure, and compute its lower integral and its
pushforward under a measurable map.
-/

namespace LatticeHC

open MeasureTheory

open scoped ENNReal

noncomputable section

/-- The fair two-point law on `{2, 1/2}`. -/
def twoPointLaw : Measure ℝ :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac (2 : ℝ) + Measure.dirac ((2 : ℝ)⁻¹))

/-- The total mass of the fair two-point law is `1`. -/
theorem twoPointLaw_apply_univ : twoPointLaw Set.univ = 1 := by
  rw [twoPointLaw, Measure.smul_apply, Measure.add_apply, measure_univ, measure_univ,
    one_add_one_eq_two, smul_eq_mul]
  exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top

/-- The fair two-point law is a probability measure. -/
instance isProbabilityMeasure_twoPointLaw : IsProbabilityMeasure twoPointLaw :=
  ⟨twoPointLaw_apply_univ⟩

/-- The lower integral against the fair two-point law is the average of the values at `2` and
`1/2`. -/
theorem lintegral_twoPointLaw (F : ℝ → ℝ≥0∞) :
    ∫⁻ t, F t ∂twoPointLaw = (2 : ℝ≥0∞)⁻¹ * (F 2 + F (2 : ℝ)⁻¹) := by
  rw [twoPointLaw, lintegral_smul_measure, lintegral_add_measure, lintegral_dirac,
    lintegral_dirac, smul_eq_mul]

/-- The pushforward of the fair two-point law under a measurable map `F` is the fair two-point
law on the images `F 2` and `F (1/2)`. -/
theorem map_twoPointLaw_eq (F : ℝ → ℝ) (hF : Measurable F) :
    twoPointLaw.map F = (2 : ℝ≥0∞)⁻¹ • (Measure.dirac (F 2) + Measure.dirac (F (2 : ℝ)⁻¹)) := by
  rw [twoPointLaw, Measure.map_smul, Measure.map_add _ _ hF,
    Measure.map_dirac' hF, Measure.map_dirac' hF]

end

end LatticeHC
