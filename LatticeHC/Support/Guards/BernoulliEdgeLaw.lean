import LatticeHC.Support.Guards.IidEdgeLaw
import LatticeHC.Support.Guards.TwoPointLaw
import LatticeHC.Support.Guards.MomentArith

/-!
# The non-degenerate witness law: i.i.d. conductances on `{2, 1/2}`

The non-vacuity witness is the i.i.d. conductance field on the edges of `ℤ^d` whose one-edge law
is the fair two-point law on `{2, 1/2}`. This file defines that law as the i.i.d. edge law of
`twoPointLaw`, and records:

* that it is a probability measure, that its edge marginals are the two-point law, and that the
  canonical coordinate field has it as its law;
* the moment clause `(e:FR-moments)` of `IsFiniteRangeLaw` with `M = 4`: for every edge, the
  moment of order `P = momentExp d` of the conductance and of its inverse is at most `4 ^ P`.

The moment bound is the reduction of the lower integral over the product space to the one-edge
integral against `twoPointLaw`, followed by the elementary extended-nonnegative arithmetic of
`twoPoint_moment_arith_ofReal`.
-/

namespace LatticeHC

open MeasureTheory

open scoped ENNReal

variable {d : ℕ}

noncomputable section

/-- The i.i.d. conductance field on the edges of `ℤ^d` whose one-edge law is the fair two-point law
on `{2, 1/2}`: the non-degenerate non-vacuity witness. -/
def bernoulliEdgeLaw (d : ℕ) : Measure (Edge d → ℝ) := iidEdgeLaw twoPointLaw

/-- The witness law is a probability measure. -/
instance isProbabilityMeasure_bernoulliEdgeLaw (d : ℕ) :
    IsProbabilityMeasure (bernoulliEdgeLaw d) := by
  unfold bernoulliEdgeLaw
  infer_instance

/-- The canonical conductance field of the witness law is the coordinate field, so its law is the
witness law itself. -/
theorem map_coord_bernoulliEdgeLaw :
    (bernoulliEdgeLaw d).map (fun (ω : Edge d → ℝ) (e : Edge d) => ω e) = bernoulliEdgeLaw d :=
  map_coord_iidEdgeLaw twoPointLaw

/-- Every edge marginal of the witness law is the fair two-point law. -/
theorem map_eval_bernoulliEdgeLaw (e : Edge d) :
    (bernoulliEdgeLaw d).map (fun ω => ω e) = twoPointLaw :=
  map_eval_iidEdgeLaw twoPointLaw e

/-- One edge under the witness law: the moment of order `P` of the conductance and of its inverse
is at most `4 ^ P`, so the `(e:FR-moments)` clause holds with `M = 4`. -/
theorem lintegral_bernoulliEdgeLaw_moment_le (e : Edge d) :
    (∫⁻ ω, ENNReal.ofReal (ω e) ^ momentExp d +
        ENNReal.ofReal (ω e) ^ (-momentExp d) ∂(bernoulliEdgeLaw d)) ^ (1 / momentExp d) ≤
      ENNReal.ofReal 4 := by
  have hF : Measurable fun t : ℝ =>
      ENNReal.ofReal t ^ momentExp d + ENNReal.ofReal t ^ (-momentExp d) := by
    fun_prop
  have hint := lintegral_iidEdgeLaw_eval (d := d) twoPointLaw e
    (fun t : ℝ => ENNReal.ofReal t ^ momentExp d + ENNReal.ofReal t ^ (-momentExp d)) hF
  rw [bernoulliEdgeLaw, hint, lintegral_twoPointLaw]
  exact twoPoint_moment_arith_ofReal (one_le_momentExp d)

/-- The unnormalized moment of the two-point witness: the lower integral of `c^P + c^{-P}` is at
most `4 ^ P`, which is what the moment clause of (H1) consumes. -/
theorem lintegral_bernoulliEdgeLaw_moment_le_four (e : Edge d) :
    (∫⁻ ω, ENNReal.ofReal (ω e) ^ momentExp d +
        ENNReal.ofReal (ω e) ^ (-momentExp d) ∂(bernoulliEdgeLaw d)) ≤
      (4 : ℝ≥0∞) ^ momentExp d := by
  have hF : Measurable fun t : ℝ =>
      ENNReal.ofReal t ^ momentExp d + ENNReal.ofReal t ^ (-momentExp d) := by fun_prop
  rw [bernoulliEdgeLaw, lintegral_iidEdgeLaw_eval (d := d) twoPointLaw e _ hF,
    lintegral_twoPointLaw]
  simp only [ENNReal.ofReal_ofNat, ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact twoPoint_moment_le_four (one_le_momentExp d)

end

end LatticeHC
