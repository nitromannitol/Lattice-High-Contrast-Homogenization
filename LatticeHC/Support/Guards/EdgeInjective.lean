import LatticeHC.Model.Symmetry

/-!
# The edge symmetries of `ℤ^d` are injective

The three families of edge symmetries of `ℤ^d` are injective maps `Edge d → Edge d`: the shift
`(x, j) ↦ (x₀ + x, j)` by a site `x₀`, the action `permuteEdge σ` of a coordinate permutation, and
the reflection `reflectEdge k` in a coordinate.
* The shift is injective by cancellation in `ℤ^d` on the first component.
* The permutation of edges is injective because the permutation of sites `x ↦ x ∘ σ⁻¹` is, and `σ`
  is injective on the direction.
* The reflection of edges is an involution, hence injective: the two computations
  `r_k (r_k x) = x` and `r_k (y - e_k) = r_k y + e_k` give `r_k (r_k x - e_k) - e_k = x`.
-/

namespace LatticeHC

open LatticeProb

variable {d : ℕ}

noncomputable section

/-- The shift of edges by a site `x` is injective. -/
theorem shiftEdgeIndex_injective (x : Site d) :
    Function.Injective (fun e : Edge d => ((x + e.1, e.2) : Edge d)) := by
  intro e e' h
  rw [Prod.mk.injEq] at h
  exact Prod.ext (add_left_cancel h.1) h.2

/-- The action of a coordinate permutation on sites is injective. -/
theorem permuteSite_injective (σ : Equiv.Perm (Fin d)) :
    Function.Injective (permuteSite (d := d) σ) := by
  intro x y h
  funext j
  have hj := congrFun h (σ j)
  simpa only [permuteSite, Equiv.symm_apply_apply] using hj

/-- The action of a coordinate permutation on edges is injective. -/
theorem permuteEdge_injective (σ : Equiv.Perm (Fin d)) :
    Function.Injective (permuteEdge (d := d) σ) := by
  intro e e' h
  rw [permuteEdge, permuteEdge, Prod.mk.injEq] at h
  exact Prod.ext (permuteSite_injective σ h.1) (σ.injective h.2)

/-- The reflection of sites in a coordinate is an involution. -/
theorem reflectSite_reflectSite (k : Fin d) (x : Site d) :
    reflectSite k (reflectSite k x) = x := by
  funext i
  by_cases hi : i = k <;> simp [reflectSite, hi]

/-- The reflection of sites in the coordinate `k` carries `y - e_k` to `r_k y + e_k`. -/
theorem reflectSite_sub_unit (k : Fin d) (y : Site d) :
    reflectSite k (y - unit k) = reflectSite k y + unit k := by
  funext i
  by_cases hi : i = k
  · subst hi
    simp [reflectSite, unit]
    ring
  · simp [reflectSite, unit, hi]

/-- The reflection of edges in a coordinate is an involution. -/
theorem reflectEdge_reflectEdge (k : Fin d) (e : Edge d) :
    reflectEdge k (reflectEdge k e) = e := by
  obtain ⟨x, j⟩ := e
  by_cases hj : j = k
  · subst hj
    simp [reflectEdge, reflectSite_sub_unit, reflectSite_reflectSite]
  · simp [reflectEdge, hj, reflectSite_reflectSite]

/-- The reflection of edges in a coordinate is injective. -/
theorem reflectEdge_injective (k : Fin d) :
    Function.Injective (reflectEdge (d := d) k) :=
  Function.LeftInverse.injective (reflectEdge_reflectEdge k)

end

end LatticeHC
