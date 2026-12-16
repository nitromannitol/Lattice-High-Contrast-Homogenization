import LatticeHC.Support.Guards.BernoulliEdgeLaw
import LatticeHC.Support.Guards.EdgeInjective
import LatticeHC.Support.Guards.FarDisjoint
import LatticeHC.Support.Guards.BlockIndep
import LatticeHC.Support.Guards.ProductReindex

/-!
# The two-point witness is a finite-range law

The i.i.d. conductance field with the fair two-point law on `{2, 1/2}` satisfies the hypothesis
family of `p:finite-range` with `M = 4` and `R = 0`:
* its law is invariant under the edge translations (the injective reindexing
  `e ↦ (x + e.src, e.dir)` of the product measure) and under the coordinate permutations and
  reflections (the injective `permuteEdge` and `reflectEdge`);
* it has range of dependence `0`: at a nonnegative range far-apart edge families are disjoint, and
  the restrictions of an i.i.d. product to disjoint coordinate blocks are independent;
* its one-edge moment of order `P = 64 (d + 1)` is at most `4^P`.

This is the non-degenerate witness, whose `δ` and `v` are not identically zero, as opposed to the
constant field of `LatticeHC/Support/Guards.lean`.
-/

namespace LatticeHC

open MeasureTheory ProbabilityTheory LatticeProb

open scoped ENNReal

variable {d : ℕ}

noncomputable section

/-- The witness law is invariant under the edge translations. -/
theorem bernoulliEdgeLaw_isEdgeShiftStationary :
    IsEdgeShiftStationary (bernoulliEdgeLaw d) := by
  intro x
  have hf : shiftEdgeField x =
      (fun ω : Edge d → ℝ => fun i : Edge d => ω (x + i.1, i.2)) := by
    funext ω i
    rfl
  rw [bernoulliEdgeLaw, iidEdgeLaw, hf]
  exact map_infinitePi_const_comp twoPointLaw (shiftEdgeIndex_injective x)

/-- The witness law is invariant under the coordinate permutations and reflections. -/
theorem bernoulliEdgeLaw_isPointSymmetric :
    IsPointSymmetric (bernoulliEdgeLaw d) := by
  refine ⟨fun σ => ?_, fun k => ?_⟩
  · rw [bernoulliEdgeLaw, iidEdgeLaw]
    simpa only [Function.comp_apply] using
      map_infinitePi_const_comp twoPointLaw (permuteEdge_injective σ)
  · rw [bernoulliEdgeLaw, iidEdgeLaw]
    simpa only [Function.comp_apply] using
      map_infinitePi_const_comp twoPointLaw (reflectEdge_injective k)

/-- The witness law has range of dependence `0`: far-apart edge families are disjoint and the
restrictions of the product measure to disjoint blocks are independent. -/
theorem bernoulliEdgeLaw_finiteRange :
    FiniteRange 0 (bernoulliEdgeLaw d) (fun ω e => ω e) := by
  intro n E hE
  rw [bernoulliEdgeLaw, iidEdgeLaw]
  exact iIndepFun_blocks_infinitePi twoPointLaw E
    (pairwiseFar_sigma_injective (le_refl 0) hE)

/-- **The two-point witness is a finite-range law**: the i.i.d. conductance field on `{2, 1/2}`
satisfies `IsFiniteRangeLaw` with `M = 4` and `R = 0`. -/
theorem bernoulliEdgeLaw_isFiniteRangeLaw :
    IsFiniteRangeLaw d 4 0 (bernoulliEdgeLaw d) (fun ω e => ω e) := by
  refine ⟨?_, ?_, bernoulliEdgeLaw_finiteRange, ?_⟩
  · rw [map_coord_bernoulliEdgeLaw]
    exact bernoulliEdgeLaw_isEdgeShiftStationary
  · rw [map_coord_bernoulliEdgeLaw]
    exact bernoulliEdgeLaw_isPointSymmetric
  · intro e
    exact lintegral_bernoulliEdgeLaw_moment_le e

end

end LatticeHC
