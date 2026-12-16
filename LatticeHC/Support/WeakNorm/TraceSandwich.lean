import LatticeHC.Support.AppendixA.CoarseEntryIntegrable
import LatticeHC.Support.AppendixA.CoarseTranslate
import LatticeHC.Support.AppendixA.Sandwich
import LatticeHC.Support.WeakNorm.BlockOscGrad
import LatticeHC.Support.WeakNorm.Multiscale

/-!
# The trace sandwich on a translated triadic cube

For `Q = z + {0, …, 3^k}^d`, `ℓ ≤ k` and any real `β`, `tr X_Q ≤ dβ + d‖avg_{Q'} X_{Q'} − β Id‖`
for `X = A, B`, the average over the children of scale `ℓ` of `Q`: the diagonal entries obey the
sandwich, translated to `Q`, and `|Z_{ii}| ≤ ‖Z‖`.
-/

open LatticeProb Matrix Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- The trace of `M` is at most `d β + d ‖S - β Id‖` when `M` is dominated by `S` on the
diagonal. -/
lemma trace_le_of_diag_le {M S : Matrix (Fin d) (Fin d) ℝ} (β : ℝ) (h : ∀ i, M i i ≤ S i i) :
    M.trace ≤ d * β + d * ‖S - β • (1 : Matrix (Fin d) (Fin d) ℝ)‖ := by
  have hi : ∀ i, S i i ≤ β + ‖S - β • (1 : Matrix (Fin d) (Fin d) ℝ)‖ := by
    intro i
    have h2 := (abs_le.1 (abs_entry_le_l2_opNorm
      (S - β • (1 : Matrix (Fin d) (Fin d) ℝ)) i i)).2
    simp at h2
    linarith
  calc M.trace = ∑ i, M i i := rfl
    _ ≤ ∑ _i : Fin d, (β + ‖S - β • (1 : Matrix (Fin d) (Fin d) ℝ)‖) :=
        Finset.sum_le_sum fun i _ => (h i).trans (hi i)
    _ = d * β + d * ‖S - β • (1 : Matrix (Fin d) (Fin d) ℝ)‖ := by
        simp

/-- The child of scale `ℓ` of `z + □` with index `y` is the child of `□` with index `y` for the
translated conductances. -/
lemma coarseB_triadicCorner_eq_shift (c : Edge d → ℝ) (hc : ∀ e, 0 < c e) (z : Site d) (ℓ : ℕ)
    (y : Fin d → ℕ) :
    coarseB c (triadicCorner z ℓ y) (3 ^ ℓ) (fun e _ => hc e) =
      coarseB (shiftEdgeField z c) (fun i => (3 ^ ℓ * y i : ℤ)) (3 ^ ℓ)
        (fun e _ => hc (z + e.1, e.2)) := by
  rw [coarseB_translate c hc (triadicCorner z ℓ y) (3 ^ ℓ),
    coarseB_translate (shiftEdgeField z c) (fun e => hc (z + e.1, e.2)) _ (3 ^ ℓ)]
  refine coarseB_congr _ _ fun e _ => ?_
  simp only [shiftEdgeField, triadicCorner, add_assoc]
  push_cast
  rfl

/-- The child of scale `ℓ` of `z + □` with index `y`, for `A`, is the child of `□` with index `y`
for the translated conductances. -/
lemma coarseA_triadicCorner_eq_shift (c : Edge d → ℝ) (hc : ∀ e, 0 < c e) (z : Site d) (ℓ : ℕ)
    (y : Fin d → ℕ) :
    coarseA c (triadicCorner z ℓ y) (3 ^ ℓ) (fun e _ => hc e) =
      coarseA (shiftEdgeField z c) (fun i => (3 ^ ℓ * y i : ℤ)) (3 ^ ℓ)
        (fun e _ => hc (z + e.1, e.2)) := by
  rw [coarseA_translate c hc (triadicCorner z ℓ y) (3 ^ ℓ),
    coarseA_translate (shiftEdgeField z c) (fun e => hc (z + e.1, e.2)) _ (3 ^ ℓ)]
  refine coarseA_congr _ _ fun e _ => ?_
  simp only [shiftEdgeField, triadicCorner, add_assoc]
  push_cast
  rfl

/-- The diagonal entries of `B_Q` are at most those of the average of `B_{Q'}` over the children
`Q'` of scale `ℓ`. -/
lemma diag_coarseB_le_childAvg (c : Edge d → ℝ) (hc : ∀ e, 0 < c e) (z : Site d) {ℓ k : ℕ}
    (hℓk : ℓ ≤ k) (i : Fin d) :
    coarseB c z (3 ^ k) (fun e _ => hc e) i i ≤
      (((triadicIndex d (k - ℓ)).card : ℝ)⁻¹ •
        ∑ y ∈ triadicIndex d (k - ℓ),
          coarseB c (triadicCorner z ℓ y) (3 ^ ℓ) (fun e _ => hc e)) i i := by
  have h1 := dotProduct_coarseB_le_avg (shiftEdgeField z c) (fun e => hc (z + e.1, e.2)) hℓk
    (Pi.single i (1 : ℝ))
  simp at h1
  rw [coarseB_translate c hc z (3 ^ k), Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    card_triadicIndex_eq_pow]
  simp_rw [coarseB_triadicCorner_eq_shift c hc z ℓ]
  have hfac : ((((3 ^ (k - ℓ)) ^ d : ℕ)) : ℝ)⁻¹ = ((3 : ℝ) ^ (d * (k - ℓ)))⁻¹ := by
    push_cast
    rw [← pow_mul, mul_comm]
  rw [hfac]
  exact h1

/-- The diagonal entries of `A_Q` are at most those of the average of `A_{Q'}` over the children
`Q'` of scale `ℓ`. -/
lemma diag_coarseA_le_childAvg (c : Edge d → ℝ) (hc : ∀ e, 0 < c e) (z : Site d) {ℓ k : ℕ}
    (hℓk : ℓ ≤ k) (i : Fin d) :
    coarseA c z (3 ^ k) (fun e _ => hc e) i i ≤
      (((triadicIndex d (k - ℓ)).card : ℝ)⁻¹ •
        ∑ y ∈ triadicIndex d (k - ℓ),
          coarseA c (triadicCorner z ℓ y) (3 ^ ℓ) (fun e _ => hc e)) i i := by
  have h1 := dotProduct_coarseA_le_avg (shiftEdgeField z c) (fun e => hc (z + e.1, e.2)) hℓk
    (Pi.single i (1 : ℝ))
  simp at h1
  rw [coarseA_translate c hc z (3 ^ k), Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    card_triadicIndex_eq_pow]
  simp_rw [coarseA_triadicCorner_eq_shift c hc z ℓ]
  have hfac : ((((3 ^ (k - ℓ)) ^ d : ℕ)) : ℝ)⁻¹ = ((3 : ℝ) ^ (d * (k - ℓ)))⁻¹ := by
    push_cast
    rw [← pow_mul, mul_comm]
  rw [hfac]
  exact h1

/-- **The trace sandwich on a translated triadic cube**: for `Q = z + {0, …, 3^k}^d`, `ℓ ≤ k`
and any real `β`, `tr B_Q ≤ d β + d ‖avg_{Q'} B_{Q'} − β Id‖` and
`tr A_Q ≤ d β + d ‖avg_{Q'} A_{Q'} − β Id‖`, the averages over the children `Q'` of scale `ℓ` of
`Q`: the diagonal entries satisfy the sandwich
`e_i·X_Q e_i ≤ avg_{Q'} e_i·X_{Q'} e_i` (`dotProduct_coarseB_le_avg`, translated by
`coarseB_translate`), and `|Z_{ii}| ≤ ‖Z‖`. -/
theorem trace_coarse_le_childAvg (c : Edge d → ℝ) (hc : ∀ e, 0 < c e) (z : Site d) {ℓ k : ℕ}
    (hℓk : ℓ ≤ k) (β : ℝ) :
    (coarseB c z (3 ^ k) (fun e _ => hc e)).trace ≤
        d * β + d * ‖((triadicIndex d (k - ℓ)).card : ℝ)⁻¹ •
          ∑ y ∈ triadicIndex d (k - ℓ), coarseB c (triadicCorner z ℓ y) (3 ^ ℓ) (fun e _ => hc e) -
          β • (1 : Matrix (Fin d) (Fin d) ℝ)‖ ∧
      (coarseA c z (3 ^ k) (fun e _ => hc e)).trace ≤
        d * β + d * ‖((triadicIndex d (k - ℓ)).card : ℝ)⁻¹ •
          ∑ y ∈ triadicIndex d (k - ℓ), coarseA c (triadicCorner z ℓ y) (3 ^ ℓ) (fun e _ => hc e) -
          β • (1 : Matrix (Fin d) (Fin d) ℝ)‖ := by
  exact ⟨trace_le_of_diag_le β (diag_coarseB_le_childAvg c hc z hℓk),
    trace_le_of_diag_le β (diag_coarseA_le_childAvg c hc z hℓk)⟩

end LatticeHC

end
