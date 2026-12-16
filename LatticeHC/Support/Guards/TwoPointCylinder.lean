import LatticeHC.Support.Guards.BernoulliEdgeLaw
import LatticeHC.Support.Guards.BernoulliPositive
import LatticeHC.Support.Guards.PositiveModification

/-!
# Cylinder events of the two-point witness

Under the witness law `bernoulliEdgeLaw d` (the i.i.d. product of the fair two-point law
`twoPointLaw` on `{2, 1/2}` over the edges of `ℤ^d`), the event that every edge of a finite set `S`
carries the value `2` (or `1/2`) has probability `2^{-|S|} > 0`, and it keeps positive probability
after intersecting with the positive cone of the coordinate field, which has full measure.

These are the ingredients for showing that the coarse-grained matrices of the witness genuinely
fluctuate: `v_k > 0`.
-/

namespace LatticeHC

open MeasureTheory

open scoped ENNReal

variable {d : ℕ}

noncomputable section

/-- The fair two-point law gives the atom `2` mass `1/2`. -/
theorem twoPointLaw_singleton_two : twoPointLaw {(2 : ℝ)} = 2⁻¹ := by
  rw [twoPointLaw, Measure.smul_apply, Measure.add_apply,
    Measure.dirac_apply_of_mem (Set.mem_singleton _),
    Measure.dirac_apply' _ (measurableSet_singleton _),
    Set.indicator_of_notMem (show (2 : ℝ)⁻¹ ∉ ({2} : Set ℝ) by norm_num)]
  simp

/-- The fair two-point law gives the atom `1/2` mass `1/2`. -/
theorem twoPointLaw_singleton_half : twoPointLaw {(2 : ℝ)⁻¹} = 2⁻¹ := by
  rw [twoPointLaw, Measure.smul_apply, Measure.add_apply,
    Measure.dirac_apply_of_mem (Set.mem_singleton _),
    Measure.dirac_apply' _ (measurableSet_singleton _),
    Set.indicator_of_notMem (show (2 : ℝ) ∉ ({(2 : ℝ)⁻¹} : Set ℝ) by norm_num)]
  simp

/-- The cylinder event that every edge of `S` carries the value `t`. -/
def constCylinder (S : Finset (Edge d)) (t : ℝ) : Set (Edge d → ℝ) :=
  Set.pi (↑S : Set (Edge d)) fun _ => {t}

/-- Membership in the constant cylinder. -/
theorem mem_constCylinder_iff {S : Finset (Edge d)} {t : ℝ} {ω : Edge d → ℝ} :
    ω ∈ constCylinder S t ↔ ∀ e ∈ S, ω e = t := by
  simp [constCylinder, Set.mem_pi]

/-- The constant cylinder is measurable. -/
theorem measurableSet_constCylinder (S : Finset (Edge d)) (t : ℝ) :
    MeasurableSet (constCylinder S t) :=
  MeasurableSet.pi S.countable_toSet fun _ _ => measurableSet_singleton _

/-- Under the witness law, a constant cylinder on an atom of mass `1/2` has probability
`2^{-|S|}`. -/
theorem bernoulliEdgeLaw_constCylinder (S : Finset (Edge d)) {t : ℝ}
    (ht : twoPointLaw {t} = 2⁻¹) :
    bernoulliEdgeLaw d (constCylinder S t) = (2⁻¹ : ℝ≥0∞) ^ S.card := by
  have h := Measure.infinitePi_pi (μ := fun _ : Edge d => twoPointLaw) (s := S)
    (t := fun _ => ({t} : Set ℝ)) fun _ _ => measurableSet_singleton _
  rw [bernoulliEdgeLaw, iidEdgeLaw, constCylinder, h]
  simp only [ht, Finset.prod_const]

/-- Constant cylinders on the atoms have positive probability. -/
theorem bernoulliEdgeLaw_constCylinder_pos (S : Finset (Edge d)) {t : ℝ}
    (ht : twoPointLaw {t} = 2⁻¹) : 0 < bernoulliEdgeLaw d (constCylinder S t) := by
  rw [bernoulliEdgeLaw_constCylinder S ht]
  exact ENNReal.pow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) _

/-- The positive cone of the coordinate field has full measure under the witness law. -/
theorem bernoulliEdgeLaw_posCone_compl :
    bernoulliEdgeLaw d (posCone fun (ω : Edge d → ℝ) (e : Edge d) => ω e)ᶜ = 0 := by
  have h := bernoulliEdgeLaw_ae_pos (d := d)
  rw [ae_iff] at h
  have hset : (posCone fun (ω : Edge d → ℝ) (e : Edge d) => ω e)ᶜ =
      {ω : Edge d → ℝ | ¬∀ e : Edge d, 0 < ω e} := by
    ext ω
    simp [posCone]
  rw [hset]
  exact h

/-- Constant cylinders on the atoms keep positive probability inside the positive cone. -/
theorem bernoulliEdgeLaw_constCylinder_inter_posCone_pos (S : Finset (Edge d)) {t : ℝ}
    (ht : twoPointLaw {t} = 2⁻¹) :
    0 < bernoulliEdgeLaw d
      (constCylinder S t ∩ posCone fun (ω : Edge d → ℝ) (e : Edge d) => ω e) := by
  rw [measure_inter_conull bernoulliEdgeLaw_posCone_compl]
  exact bernoulliEdgeLaw_constCylinder_pos S ht

end

end LatticeHC
