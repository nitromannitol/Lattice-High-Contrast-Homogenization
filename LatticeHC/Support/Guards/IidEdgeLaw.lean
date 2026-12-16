import LatticeHC.Model.Hypotheses

/-!
# The i.i.d. conductance field on the edges of `ℤ^d`

For an arbitrary one-edge law `ν`, the law of the i.i.d. conductance field on the edges of `ℤ^d`
is the infinite product measure `⨂_{e : Edge d} ν` on `Edge d → ℝ`, built with Mathlib's
`Measure.infinitePi`. Keeping `ν` arbitrary makes this file independent of the particular
one-edge law that is eventually chosen.

We record that the product is a probability measure, that every edge marginal is `ν`
(and hence that lower integrals of functions of one edge reduce to one-edge integrals), and that
the canonical coordinate field of the product has the product measure as its law.
-/

namespace LatticeHC

open MeasureTheory

open scoped ENNReal

variable {d : ℕ}

noncomputable section

/-- The law of an i.i.d. conductance field on the edges of `ℤ^d` with one-edge law `ν`. -/
def iidEdgeLaw (ν : Measure ℝ) [IsProbabilityMeasure ν] : Measure (Edge d → ℝ) :=
  Measure.infinitePi fun _ : Edge d => ν

/-- The i.i.d. edge law is a probability measure. -/
instance isProbabilityMeasure_iidEdgeLaw (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (iidEdgeLaw (d := d) ν) := by
  unfold iidEdgeLaw
  infer_instance

/-- Each coordinate of the field is measurable. -/
theorem measurable_eval_edge (e : Edge d) : Measurable fun ω : Edge d → ℝ => ω e :=
  measurable_pi_apply e

/-- Every edge marginal of the i.i.d. law is the one-edge law. -/
theorem map_eval_iidEdgeLaw (ν : Measure ℝ) [IsProbabilityMeasure ν] (e : Edge d) :
    (iidEdgeLaw (d := d) ν).map (fun ω => ω e) = ν :=
  Measure.infinitePi_map_eval (fun _ : Edge d => ν) e

/-- A lower integral of a function of one edge, under the i.i.d. law, is the one-edge integral. -/
theorem lintegral_iidEdgeLaw_eval (ν : Measure ℝ) [IsProbabilityMeasure ν] (e : Edge d)
    (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ ω, F (ω e) ∂(iidEdgeLaw (d := d) ν) = ∫⁻ t, F t ∂ν := by
  rw [← lintegral_map hF (measurable_eval_edge e), map_eval_iidEdgeLaw (d := d) ν e]

/-- The canonical conductance field of the i.i.d. law is the coordinate field, so its law is the
i.i.d. law itself. -/
theorem map_coord_iidEdgeLaw (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    (iidEdgeLaw (d := d) ν).map (fun (ω : Edge d → ℝ) (e : Edge d) => ω e) =
      iidEdgeLaw (d := d) ν :=
  Measure.map_id

end

end LatticeHC
