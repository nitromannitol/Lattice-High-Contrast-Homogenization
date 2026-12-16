import LatticeHC.Model
import LatticeHC.Support.Guards.BernoulliPositive

/-!
# The positive modification of an almost surely positive field

The frozen anchors ask for conductances that are positive pointwise (`∀ ω e, 0 < c ω e`), while a
random field such as the i.i.d. two-point witness `bernoulliEdgeLaw` is positive only almost surely
on its product space. The positive modification `posMod c` equals `c` on the measurable event that
every conductance is positive and is `1` elsewhere; it is pointwise positive, measurable when `c`
is, and equal to `c` almost surely when `c` is almost surely positive. Specialised to the coordinate
field of `bernoulliEdgeLaw`, this gives the witness field `witnessField d`, the pointwise-positive
representative of the non-degenerate witness.
-/

namespace LatticeHC

open MeasureTheory

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- The event that every conductance is positive. -/
def posCone (c : Ω → Edge d → ℝ) : Set Ω := {ω | ∀ e, 0 < c ω e}

/-- The positive cone is measurable when the field is: a countable intersection. -/
theorem measurableSet_posCone {c : Ω → Edge d → ℝ} (hcm : ∀ e, Measurable fun ω => c ω e) :
    MeasurableSet (posCone c) := by
  have : posCone c = ⋂ e : Edge d, {ω : Ω | 0 < c ω e} := by
    ext ω; simp [posCone]
  rw [this]
  exact MeasurableSet.iInter fun e => measurableSet_lt measurable_const (hcm e)

open scoped Classical in
/-- The field modified to `1` off the positive cone. -/
noncomputable def posMod (c : Ω → Edge d → ℝ) (ω : Ω) (e : Edge d) : ℝ :=
  if ω ∈ posCone c then c ω e else 1

omit [MeasurableSpace Ω] in
/-- The positive modification is positive everywhere. -/
theorem posMod_pos (c : Ω → Edge d → ℝ) : ∀ ω e, 0 < posMod c ω e := by
  intro ω e
  unfold posMod
  split_ifs with h
  · exact h e
  · exact one_pos

/-- The positive modification is measurable when the field is. -/
theorem measurable_posMod {c : Ω → Edge d → ℝ} (hcm : ∀ e, Measurable fun ω => c ω e) :
    ∀ e, Measurable fun ω => posMod c ω e := by
  intro e
  unfold posMod
  exact Measurable.ite (measurableSet_posCone hcm) (hcm e) measurable_const

omit [MeasurableSpace Ω] in
/-- On the positive cone the modification is the field itself. -/
theorem posMod_eq_of_mem {c : Ω → Edge d → ℝ} {ω : Ω} (h : ω ∈ posCone c) :
    posMod c ω = c ω := by
  funext e
  simp only [posMod, if_pos h]

/-- An almost surely positive field equals its positive modification almost surely. -/
theorem posMod_ae_eq {μ : Measure Ω} {c : Ω → Edge d → ℝ} (h : ∀ᵐ ω ∂μ, ∀ e, 0 < c ω e) :
    ∀ᵐ ω ∂μ, posMod c ω = c ω := by
  filter_upwards [h] with ω hω
  exact posMod_eq_of_mem hω

/-- The pointwise-positive representative of the two-point witness: the positive modification of
the coordinate field on the product space of `bernoulliEdgeLaw`. -/
noncomputable def witnessField (d : ℕ) : (Edge d → ℝ) → Edge d → ℝ :=
  posMod fun (ω : Edge d → ℝ) (e : Edge d) => ω e

/-- The witness field is positive everywhere. -/
theorem witnessField_pos (d : ℕ) : ∀ ω e, 0 < witnessField d ω e :=
  posMod_pos _

/-- The witness field is measurable. -/
theorem measurable_witnessField (d : ℕ) : ∀ e, Measurable fun ω => witnessField d ω e :=
  measurable_posMod fun e => measurable_pi_apply e

/-- The witness field equals the coordinate field almost surely under `bernoulliEdgeLaw`. -/
theorem witnessField_ae_eq (d : ℕ) : ∀ᵐ ω ∂(bernoulliEdgeLaw d), witnessField d ω = ω :=
  posMod_ae_eq (bernoulliEdgeLaw_ae_pos (d := d))

end LatticeHC
