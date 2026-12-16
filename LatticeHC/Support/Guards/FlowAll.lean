import LatticeHC.Support.TwoScale.GreenFlow

/-!
# The flow of a finitely supported source on all of `ℤ^d`

The flow `greenFlow` of `GreenFlow.lean` is cut off to the edges of a box and rescaled by `L⁻¹`, so
it only serves the source set `U = openBox d L`. Thomson's principle on an arbitrary finite set `U`
needs the same flow without the cutoff and without the scaling:
`flowOf U a = Σ_{x ∈ U} a_x ∇G₀(· − x)` with `G₀ = srwGreenInf/(2d)`.
* `sum_flowOf_divergence`: for `d ≥ 3` the divergence of `flowOf U a` is `a` at every site, for a
  source `a` supported in `U`; this is the identity `sum_second_difference_srwGreenInf` (the
  discrete Laplacian of `G₀` is the Dirac mass at the origin) summed against `a`.
* `abs_flowOf_le`: the flow is bounded edgewise by the corresponding combination of the gradients
  of the Green kernel.
-/

namespace LatticeHC

open LatticeProb

variable {d : ℕ}

noncomputable section

/-- The flow of a finitely supported source, built from the lattice Green kernel on all of `ℤ^d`:
`Σ_{x ∈ U} a_x ∇G₀(· − x)` with `G₀ = srwGreenInf/(2d)`. -/
def flowOf (U : Finset (Site d)) (a : Site d → ℝ) (e : Edge d) : ℝ :=
  ∑ x ∈ U, a x * ((srwGreenInf d (e.tgt - x) - srwGreenInf d (e.src - x)) / (2 * d))

/-- **The flow of a finitely supported source has divergence equal to the source**: for `d ≥ 3` and
`a` vanishing off `U`, `Σ_j (I(y − e_j, j) − I(y, j)) = a y` at every site `y`, for
`I = flowOf U a`. This is `sum_second_difference_srwGreenInf` summed against `a`. -/
theorem sum_flowOf_divergence (hd : 3 ≤ d) (U : Finset (Site d)) (a : Site d → ℝ)
    (ha : ∀ x, x ∉ U → a x = 0) (y : Site d) :
    ∑ j : Fin d, (flowOf U a (y - unit j, j) - flowOf U a (y, j)) = a y := by
  have hd0 : (2 * (d : ℝ)) ≠ 0 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hterm : ∀ j : Fin d, flowOf U a (y - unit j, j) - flowOf U a (y, j) =
      ∑ x ∈ U, a x * ((2 * srwGreenInf d (y - x) - srwGreenInf d (y - x + unit j)
        - srwGreenInf d (y - x - unit j)) / (2 * d)) := by
    intro j
    rw [flowOf, flowOf, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Edge.tgt, Edge.src, sub_add_cancel]
    have e1 : y + unit j - x = y - x + unit j := by abel
    have e2 : y - unit j - x = y - x - unit j := by abel
    rw [e1, e2, ← mul_sub]
    ring
  rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_comm]
  have hx : ∀ x ∈ U, ∑ j : Fin d, a x *
      ((2 * srwGreenInf d (y - x) - srwGreenInf d (y - x + unit j)
        - srwGreenInf d (y - x - unit j)) / (2 * d)) = if y = x then a x else 0 := by
    intro x _
    rw [← Finset.mul_sum, ← Finset.sum_div, sum_second_difference_srwGreenInf hd (y - x)]
    simp only [sub_eq_zero]
    split_ifs
    · field_simp
    · simp
  rw [Finset.sum_congr rfl hx, Finset.sum_ite_eq]
  by_cases hy : y ∈ U
  · rw [if_pos hy]
  · rw [if_neg hy, ha y hy]

/-- **The flow of a finitely supported source is bounded by the Green-kernel gradients**: for every
edge `e`, `|flowOf U a e| ≤ Σ_{x ∈ U} |a x| |G(e.tgt − x) − G(e.src − x)| / (2d)`. -/
theorem abs_flowOf_le (U : Finset (Site d)) (a : Site d → ℝ) (e : Edge d) :
    |flowOf U a e| ≤ ∑ x ∈ U, |a x| *
      (|srwGreenInf d (e.tgt - x) - srwGreenInf d (e.src - x)| / (2 * d)) := by
  have h2 : |2 * (d : ℝ)| = 2 * d := abs_of_nonneg (by positivity)
  unfold flowOf
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_))
  rw [abs_mul, abs_div, h2]

end

end LatticeHC
