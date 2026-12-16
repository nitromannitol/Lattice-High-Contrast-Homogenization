import LatticeHC.Support.AppendixA.CoarseDefs
import LatticeHC.Support.AppendixA.CoarseDuality

/-!
# Diagonal entries of the coarse-grained matrices under duality

The duality `A_□⁻¹ ⪯ B_□` between the two coarse-grained matrices (`e:J-response`, in the form
`2 p·q ≤ p·A_□ p + q·B_□ q`, `two_mul_dotProduct_le_coarse`) gives, on each diagonal entry,
`A_ii · B_ii ≥ 1`; in particular both diagonal entries are positive. Testing the form inequality
with `p = e_i` and `q = x • e_i` gives `2 x ≤ A_ii + x² B_ii` for every real `x`, and the choice
`x = B_ii⁻¹` yields the product bound.

This is the pointwise half of the proof that the gap `δ_n = a_n − b_n⁻¹` of the two-point witness
is positive: integrating `B_ii ≥ A_ii⁻¹` and using the strict Jensen inequality for `x ↦ x⁻¹` on
the non-constant `A_ii`.
-/

namespace LatticeHC

open LatticeProb Matrix

variable {d : ℕ}

/-- The diagonal entries of `A_□` are nonnegative. -/
theorem coarseA_diag_nonneg (c : Edge d → ℝ) (z : Site d) (L : ℕ)
    (hc : ∀ e ∈ edgesOf z L, 0 < c e) (i : Fin d) : 0 ≤ coarseA c z L hc i i := by
  have h := coarseA_form_nonneg c z L hc (Pi.single i 1)
  simpa using h

/-- The diagonal entries of `B_□` are nonnegative. -/
theorem coarseB_diag_nonneg (c : Edge d → ℝ) (z : Site d) (L : ℕ)
    (hc : ∀ e ∈ edgesOf z L, 0 < c e) (i : Fin d) : 0 ≤ coarseB c z L hc i i := by
  have h := coarseB_form_nonneg c z L hc (Pi.single i 1)
  simpa using h

/-- Testing `e:J-response` with `p = e_i` and `q = x • e_i`: `2 x ≤ A_ii + x² B_ii`. -/
theorem two_mul_le_coarseA_diag_add_sq_mul_coarseB_diag (c : Edge d → ℝ) (z : Site d) {L : ℕ}
    (hL : 1 ≤ L) (hc : ∀ e ∈ edgesOf z L, 0 < c e) (i : Fin d) (x : ℝ) :
    2 * x ≤ coarseA c z L hc i i + x ^ 2 * coarseB c z L hc i i := by
  have h := two_mul_dotProduct_le_coarse c z hL hc (Pi.single i 1) (x • Pi.single i 1)
  simp [Matrix.mulVec_smul] at h
  rw [sq, mul_assoc]
  exact h

/-- The diagonal entries of `B_□` are positive. -/
theorem coarseB_diag_pos (c : Edge d → ℝ) (z : Site d) {L : ℕ} (hL : 1 ≤ L)
    (hc : ∀ e ∈ edgesOf z L, 0 < c e) (i : Fin d) : 0 < coarseB c z L hc i i := by
  refine lt_of_le_of_ne (coarseB_diag_nonneg c z L hc i) fun h0 => ?_
  have key := two_mul_le_coarseA_diag_add_sq_mul_coarseB_diag c z hL hc i
    (coarseA c z L hc i i / 2 + 1)
  rw [← h0] at key
  linarith

/-- **Diagonal duality**: `A_ii · B_ii ≥ 1` on every cube of side `L ≥ 1`. -/
theorem one_le_coarseA_diag_mul_coarseB_diag (c : Edge d → ℝ) (z : Site d) {L : ℕ}
    (hL : 1 ≤ L) (hc : ∀ e ∈ edgesOf z L, 0 < c e) (i : Fin d) :
    1 ≤ coarseA c z L hc i i * coarseB c z L hc i i := by
  have hB := coarseB_diag_pos c z hL hc i
  have key := two_mul_le_coarseA_diag_add_sq_mul_coarseB_diag c z hL hc i
    (coarseB c z L hc i i)⁻¹
  set A := coarseA c z L hc i i
  set B := coarseB c z L hc i i
  have h1 : B⁻¹ ^ 2 * B = B⁻¹ := by
    rw [sq, mul_assoc, inv_mul_cancel₀ hB.ne', mul_one]
  rw [h1] at key
  have h2 : B⁻¹ ≤ A := by linarith
  calc (1 : ℝ) = B⁻¹ * B := (inv_mul_cancel₀ hB.ne').symm
    _ ≤ A * B := mul_le_mul_of_nonneg_right h2 hB.le

/-- The diagonal entries of `A_□` are positive. -/
theorem coarseA_diag_pos (c : Edge d → ℝ) (z : Site d) {L : ℕ} (hL : 1 ≤ L)
    (hc : ∀ e ∈ edgesOf z L, 0 < c e) (i : Fin d) : 0 < coarseA c z L hc i i := by
  refine lt_of_le_of_ne (coarseA_diag_nonneg c z L hc i) fun h0 => ?_
  have h := one_le_coarseA_diag_mul_coarseB_diag c z hL hc i
  rw [← h0, zero_mul] at h
  exact absurd h (by norm_num)

/-- `A_ii⁻¹ ≤ B_ii`. -/
theorem inv_coarseA_diag_le_coarseB_diag (c : Edge d → ℝ) (z : Site d) {L : ℕ} (hL : 1 ≤ L)
    (hc : ∀ e ∈ edgesOf z L, 0 < c e) (i : Fin d) :
    (coarseA c z L hc i i)⁻¹ ≤ coarseB c z L hc i i :=
  (inv_le_iff_one_le_mul₀' (coarseA_diag_pos c z hL hc i)).2
    (one_le_coarseA_diag_mul_coarseB_diag c z hL hc i)

end LatticeHC
