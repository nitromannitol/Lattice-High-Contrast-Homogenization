import LatticeHC.Model

/-!
# The shift action on a translation-invariant law of edge fields

A law `ν` of conductance fields on the edges of `ℤ^d` that is invariant under the edge translations
(`IsEdgeShiftStationary ν`) carries the shift action `(τ_x ω)_e = ω_{x+e}` as a measure-preserving
`ℤ^d`-action in the sense of `LatticeAction`, and the coordinate field `ω ↦ ω` is stationary for
it, since `ω_{x+e} = (τ_x ω)_e` holds pointwise.

This is the probability space on which the non-degenerate witness `bernoulliEdgeLaw` (a
translation-invariant i.i.d. law) is fed to the frozen anchors `t:general`, `p:coarse`,
`l:diffusivity`, whose standing hypotheses ask for a `LatticeAction` and `IsStationary`.
-/

namespace LatticeHC

open MeasureTheory LatticeProb

variable {d : ℕ}

/-- The shift action `(τ_x ω)_e = ω_{x+e}` of `ℤ^d` on a translation-invariant law of edge
fields: a measure-preserving action in the sense of `LatticeAction`. -/
noncomputable def shiftAction (ν : Measure (Edge d → ℝ)) (hν : IsEdgeShiftStationary ν) :
    LatticeAction d ν where
  act x ω := shiftEdgeField x ω
  act_zero ω := by
    funext e
    simp [shiftEdgeField]
  act_add x y ω := by
    funext e
    show ω (x + y + e.1, e.2) = ω (y + (x + e.1), e.2)
    rw [show x + y + e.1 = y + (x + e.1) by abel]
  measurable_act x := measurable_pi_lambda _ fun e => measurable_pi_apply _
  map_act x := hν x

/-- The shift action acts by `shiftEdgeField`. -/
theorem shiftAction_act (ν : Measure (Edge d → ℝ)) (hν : IsEdgeShiftStationary ν) (x : Site d)
    (ω : Edge d → ℝ) : (shiftAction ν hν).act x ω = shiftEdgeField x ω := rfl

/-- The coordinate field `ω ↦ ω` is stationary for the shift action: the identity
`ω (x + e) = (τ_x ω) e` holds pointwise, hence almost surely. -/
theorem isStationary_coord_shiftAction (ν : Measure (Edge d → ℝ))
    (hν : IsEdgeShiftStationary ν) :
    IsStationary (shiftAction ν hν) (fun ω e => ω e) :=
  fun _ _ => Filter.Eventually.of_forall fun _ => rfl

end LatticeHC
