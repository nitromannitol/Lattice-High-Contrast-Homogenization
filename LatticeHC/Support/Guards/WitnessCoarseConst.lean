import LatticeHC.Support.AppendixA.CoarseDefs
import LatticeHC.Support.Guards.CoarseConstA
import LatticeHC.Support.Guards.PositiveModification

/-!
# The witness coarse matrix on a constant configuration

Deterministic ingredients for the fluctuation of the coarse-grained matrices of the two-point
witness. On a configuration whose edges in the cube all carry the value `t > 0` and which lies in
the positive cone, the witness field `witnessField d` agrees with the constant field `t` on the
cube, so its coarse-grained matrix `A_□` is `t • Id` (`coarseA_congr`, `coarseA_const`). The `ℓ²`
operator norm of `X − a • Id` dominates every diagonal entry `|X_{ii} − a|`. And for every real
`a`, one of `|2 − a|`, `|1/2 − a|` is at least `3/4`. Together these give the lower bound on `v_k`
for the witness.
-/

namespace LatticeHC

open LatticeProb Matrix

open scoped Matrix.Norms.L2Operator

variable {d : ℕ}

/-- On a configuration in the positive cone whose edges in `□ = z + {0,…,L}^d` all carry the
value `t > 0`, the coarse-grained matrix of the witness field is `t • Id`. -/
theorem coarseA_witnessField_of_const {ω : Edge d → ℝ} (hpos : ∀ e, 0 < ω e) {z : Site d}
    {L : ℕ} (hL : 1 ≤ L) {t : ℝ} (ht : 0 < t) (hω : ∀ e ∈ edgesOf z L, ω e = t) :
    coarseA (witnessField d ω) z L (fun e _ => witnessField_pos d ω e) =
      t • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have hw : witnessField d ω = ω :=
    posMod_eq_of_mem (c := fun (ω : Edge d → ℝ) (e : Edge d) => ω e) hpos
  have hc' : ∀ e ∈ edgesOf z L, 0 < (fun _ : Edge d => t) e := fun _ _ => ht
  rw [coarseA_congr (fun e _ => witnessField_pos d ω e) hc'
    (fun e he => (congrFun hw e).trans (hω e he))]
  exact coarseA_const t ht z hL hc'

/-- A diagonal entry of `X − a • Id` is dominated by the operator norm. -/
theorem abs_diag_sub_le_opNorm_sub_smul_one (X : Matrix (Fin d) (Fin d) ℝ) (a : ℝ) (i : Fin d) :
    |X i i - a| ≤ ‖X - a • (1 : Matrix (Fin d) (Fin d) ℝ)‖ := by
  classical
  have h := abs_dotProduct_mulVec_le_opNorm (X - a • (1 : Matrix (Fin d) (Fin d) ℝ))
    (Pi.single i 1)
  simpa using h

/-- For every real `a`, one of the two atoms `2`, `1/2` is at distance at least `3/4` from `a`. -/
theorem three_quarters_le_max_abs_two_half (a : ℝ) :
    3 / 4 ≤ max |2 - a| |(2 : ℝ)⁻¹ - a| := by
  rcases le_or_gt (3 / 4) |2 - a| with h | h
  · exact le_max_of_le_left h
  · have h' := abs_lt.1 h
    refine le_max_of_le_right (le_abs.2 (Or.inr ?_))
    norm_num
    linarith [h'.1, h'.2]

end LatticeHC
