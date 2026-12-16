import LatticeHC.Support.Guards.CoarseUnitDiag

/-!
# The side-one coarse-grained matrix is not a constant functional of the conductances

On a cube of side one the diagonal of `A_□` is the face-weighted sum of the conductances of the
edges in that direction (`coarseA_one_apply_self`). The face weights are positive, so this sum is
strictly positive, and it changes when the conductances change. In particular:
* the constant fields `1` and `2` give different coarse-grained matrices, so `c ↦ A_□` is not a
  constant functional;
* on the support of the two-point witness, the constant configurations `2` and `1/2` take different
  values of the diagonal, so the diagonal is not a constant random variable on the family.

The second statement is the formal record that the right-hand sides `v_k` of the weak-norm
displays are not identically zero on the witness family. The converse (that they are identically
zero on the constant field) is the degeneracy that motivated the witness.
-/

namespace LatticeHC

open LatticeProb Matrix

variable {d : ℕ}

noncomputable section

/-- The face-weighted sum of the conductances of the side-one cube in one direction is positive:
the edge `(0, j)` lies in the cube and its face weight is positive. -/
theorem faceWeight_sum_pos (j : Fin d) :
    0 < ∑ e ∈ (edgesOf (0 : Site d) 1).filter (fun e => e.2 = j), faceWeight 0 1 e := by
  have he₀ : ((0 : Site d), j) ∈ (edgesOf (0 : Site d) 1).filter (fun e => e.2 = j) := by
    rw [Finset.mem_filter]
    refine ⟨?_, rfl⟩
    rw [mem_edgesOf_iff_coord]
    intro i
    by_cases hi : i = j
    · left
      exact ⟨hi, by simp, by simp⟩
    · right
      exact ⟨hi, by simp, by simp⟩
  have hpos : 0 < faceWeight 0 1 ((0 : Site d), j) := by
    unfold faceWeight
    positivity
  exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun e _ => by unfold faceWeight; positivity) he₀)

/-- The diagonal of the side-one coarse-grained matrix at the constant field `κ` is `κ` times the
face-weighted sum of the direction. -/
theorem coarseA_one_const_apply_self (κ : ℝ) (hκ : 0 < κ) (hd : 0 < d) (j : Fin d) :
    coarseA (fun _ : Edge d => κ) 0 1 (fun _ _ => hκ) j j =
      κ * ∑ e ∈ (edgesOf (0 : Site d) 1).filter (fun e => e.2 = j), faceWeight 0 1 e := by
  rw [coarseA_one_apply_self (fun _ : Edge d => κ) 0 (fun _ _ => hκ) hd j]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ => by ring

/-- **The side-one coarse-grained matrix is not a constant functional of the conductances**: the
constant fields `1` and `2` give different values of the diagonal. -/
theorem coarseA_one_diag_not_constant (hd : 0 < d) (j : Fin d) :
    coarseA (fun _ : Edge d => (1 : ℝ)) 0 1 (fun _ _ => one_pos) j j ≠
      coarseA (fun _ : Edge d => (2 : ℝ)) 0 1 (fun _ _ => two_pos) j j := by
  rw [coarseA_one_const_apply_self 1 one_pos hd j,
    coarseA_one_const_apply_self 2 two_pos hd j]
  have hS := faceWeight_sum_pos j
  intro h
  nlinarith

/-- The explicit side-one diagonal functional of a conductance field. -/
def unitDiag (c : Edge d → ℝ) (j : Fin d) : ℝ :=
  ∑ e ∈ (edgesOf (0 : Site d) 1).filter (fun e => e.2 = j), faceWeight 0 1 e * c e

/-- The explicit diagonal functional agrees with the diagonal of `A_□` for a positive field. -/
theorem unitDiag_eq_coarseA_one (c : Edge d → ℝ)
    (hc : ∀ e ∈ edgesOf (0 : Site d) 1, 0 < c e) (hd : 0 < d) (j : Fin d) :
    unitDiag c j = coarseA c 0 1 hc j j :=
  (coarseA_one_apply_self c 0 hc hd j).symm

/-- **The side-one diagonal is not constant on the support of the two-point witness**: the
constant configurations `2` and `1/2` (both in `{2, 1/2}` on every edge) take different values of
`unitDiag`. -/
theorem unitDiag_two_ne_unitDiag_half (j : Fin d) :
    unitDiag (fun _ : Edge d => (2 : ℝ)) j ≠ unitDiag (fun _ : Edge d => (2 : ℝ)⁻¹) j := by
  unfold unitDiag
  have hS := faceWeight_sum_pos j
  have h2 : (∑ e ∈ (edgesOf (0 : Site d) 1).filter (fun e => e.2 = j),
      faceWeight 0 1 e * (2 : ℝ)) =
      2 * ∑ e ∈ (edgesOf (0 : Site d) 1).filter (fun e => e.2 = j), faceWeight 0 1 e := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by ring
  have hh : (∑ e ∈ (edgesOf (0 : Site d) 1).filter (fun e => e.2 = j),
      faceWeight 0 1 e * (2 : ℝ)⁻¹) =
      (2 : ℝ)⁻¹ * ∑ e ∈ (edgesOf (0 : Site d) 1).filter (fun e => e.2 = j), faceWeight 0 1 e := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by ring
  rw [h2, hh]
  intro h
  nlinarith

end

end LatticeHC
