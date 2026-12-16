import LatticeHC.Support.Guards.BernoulliEdgeLaw
import LatticeHC.Support.Guards.InfinitePiForall

/-!
# The two-point witness is almost surely positive

The fair two-point law gives the positive half-line full measure, so the i.i.d. product law on the
edges of `ℤ^d` gives full measure to the event that every conductance is positive. This is the
almost-sure positivity that the hypotheses of `t:general` ask for pointwise; on the full product
space the coordinate field is positive almost everywhere, and the restriction to the positive
configurations (a measurable subset of full measure) is the probability space on which the
pointwise hypothesis `∀ ω e, 0 < c ω e` holds.
-/

namespace LatticeHC

open MeasureTheory

open scoped ENNReal

variable {d : ℕ}

noncomputable section

/-- The fair two-point law gives the positive half-line full measure. -/
theorem twoPointLaw_Ioi_zero : twoPointLaw (Set.Ioi (0 : ℝ)) = 1 := by
  rw [twoPointLaw, Measure.smul_apply, Measure.add_apply]
  simp only [Measure.dirac_apply]
  rw [Set.indicator_of_mem (show (2 : ℝ) ∈ Set.Ioi 0 by norm_num),
    Set.indicator_of_mem (show (2 : ℝ)⁻¹ ∈ Set.Ioi 0 by norm_num)]
  simp only [Pi.one_apply, smul_eq_mul]
  rw [one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

/-- Almost every conductance of the two-point witness is positive, every edge at once. -/
theorem bernoulliEdgeLaw_ae_pos :
    ∀ᵐ ω ∂(bernoulliEdgeLaw d), ∀ e : Edge d, 0 < ω e := by
  simpa only [bernoulliEdgeLaw, iidEdgeLaw, Set.mem_Ioi] using
    infinitePi_const_ae_forall_mem (ι := Edge d) (α := ℝ) twoPointLaw measurableSet_Ioi
      twoPointLaw_Ioi_zero

/-- The fair two-point law gives `[1/2, ∞)` full measure. -/
theorem twoPointLaw_Ici_half : twoPointLaw (Set.Ici ((2 : ℝ)⁻¹)) = 1 := by
  rw [twoPointLaw, Measure.smul_apply, Measure.add_apply]
  simp only [Measure.dirac_apply]
  rw [Set.indicator_of_mem (show (2 : ℝ) ∈ Set.Ici (2 : ℝ)⁻¹ by norm_num),
    Set.indicator_of_mem (show (2 : ℝ)⁻¹ ∈ Set.Ici (2 : ℝ)⁻¹ by norm_num)]
  simp only [Pi.one_apply, smul_eq_mul]
  rw [one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

/-- Almost every conductance of the two-point witness is at least `1/2`, every edge at once. -/
theorem bernoulliEdgeLaw_ae_half_le :
    ∀ᵐ ω ∂(bernoulliEdgeLaw d), ∀ e : Edge d, (2 : ℝ)⁻¹ ≤ ω e := by
  simpa only [bernoulliEdgeLaw, iidEdgeLaw, Set.mem_Ici] using
    infinitePi_const_ae_forall_mem (ι := Edge d) (α := ℝ) twoPointLaw measurableSet_Ici
      twoPointLaw_Ici_half

end

end LatticeHC
