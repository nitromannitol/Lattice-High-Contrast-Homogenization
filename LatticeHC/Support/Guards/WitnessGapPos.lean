import LatticeHC.Frozen.FiniteRangeRate
import LatticeHC.Support.AppendixA.CoarseEntryIntegrable
import LatticeHC.Support.Guards.CoarseDiagDuality
import LatticeHC.Support.Guards.StrictMeanInverse
import LatticeHC.Support.Guards.WitnessEntryBounds
import LatticeHC.Support.Guards.WitnessFiniteRange

/-!
# The gap of the two-point witness is positive at every scale

The gap `δ_n = a_n − b_n⁻¹` of the two-point witness is strictly positive at every scale, so the
geometric decay `δ_n ≤ C 3^{−κ(n − r_R)}` of `p:finite-range` has content on a genuinely
disordered law.

Route: on every cube the diagonal duality gives `B_ii ≥ A_ii⁻¹` pointwise (`e:J-response`), so
`b_n = E B_ii ≥ E A_ii⁻¹`. The entry `A_ii` is almost surely in `[1/2, 2]`, integrable, and not
almost surely constant on the witness, so the strict Jensen inequality for `x ↦ x⁻¹` gives
`E A_ii⁻¹ > (E A_ii)⁻¹ = a_n⁻¹`. Hence `a_n b_n > 1`, i.e. `δ_n > 0`. The strict duality gap
`B_□⁻¹ ≺ A_□` is not needed.

* `triadicA_witness_diag_ae_half_le`: `A_ii ≥ 1/2` almost surely, from `A_ii B_ii ≥ 1` and
  `B_ii ≤ 2`.
* `integral_inv_triadicA_le_integral_triadicB`: `E A_ii⁻¹ ≤ E B_ii`.
* `witness_gap_pos`: `a_n − b_n⁻¹ > 0` for any scalar means `a_n, b_n` of the coarse matrices.
* `frozen_finite_range_gap_pos_on_two_point_law`: `p:finite-range` at the witness, together with
  `δ_n > 0` for all `n`.
-/

namespace LatticeHC

open MeasureTheory LatticeProb

variable {d : ℕ}

/-- The diagonal entries of `A_{□_n}` of the witness are at least `1/2` almost surely. -/
theorem triadicA_witness_diag_ae_half_le (n : ℕ) :
    ∀ᵐ ω ∂(bernoulliEdgeLaw d), ∀ i : Fin d,
      (2 : ℝ)⁻¹ ≤ triadicA (witnessField d) (witnessField_pos d) n ω i i := by
  filter_upwards [triadicB_witness_diag_ae_le_two (d := d) n] with ω hB i
  have hL : 1 ≤ 3 ^ n := Nat.one_le_pow _ _ (by norm_num)
  have hc : ∀ e ∈ edgesOf (0 : Site d) (3 ^ n), 0 < witnessField d ω e :=
    fun e _ => witnessField_pos d ω e
  have h1 := one_le_coarseA_diag_mul_coarseB_diag (witnessField d ω) 0 hL hc i
  have hA0 := coarseA_diag_nonneg (witnessField d ω) 0 (3 ^ n) hc i
  have hBi : coarseB (witnessField d ω) 0 (3 ^ n) hc i i ≤ 2 := hB i
  have h2 : 1 ≤ coarseA (witnessField d ω) 0 (3 ^ n) hc i i * 2 :=
    h1.trans (mul_le_mul_of_nonneg_left hBi hA0)
  show (2 : ℝ)⁻¹ ≤ coarseA (witnessField d ω) 0 (3 ^ n) hc i i
  linarith

/-- The diagonal entries of `A_{□_n}` of the witness are integrable. -/
theorem integrable_triadicA_witness_diag (n : ℕ) (i : Fin d) :
    Integrable (fun ω => triadicA (witnessField d) (witnessField_pos d) n ω i i)
      (bernoulliEdgeLaw d) :=
  (integrable_coarse_entry_of_isFiniteRangeLaw (witnessField_pos d) (measurable_witnessField d)
    (witnessField_isFiniteRangeLaw d) n i i).1

/-- The diagonal entries of `B_{□_n}` of the witness are integrable. -/
theorem integrable_triadicB_witness_diag (n : ℕ) (i : Fin d) :
    Integrable (fun ω => triadicB (witnessField d) (witnessField_pos d) n ω i i)
      (bernoulliEdgeLaw d) :=
  (integrable_coarse_entry_of_isFiniteRangeLaw (witnessField_pos d) (measurable_witnessField d)
    (witnessField_isFiniteRangeLaw d) n i i).2

/-- The mean of `B_ii` dominates the mean of `A_ii⁻¹` (diagonal duality, integrated). -/
theorem integral_inv_triadicA_le_integral_triadicB (n : ℕ) (i : Fin d) :
    ∫ ω, (triadicA (witnessField d) (witnessField_pos d) n ω i i)⁻¹ ∂(bernoulliEdgeLaw d) ≤
      ∫ ω, triadicB (witnessField d) (witnessField_pos d) n ω i i ∂(bernoulliEdgeLaw d) :=
  integral_mono
    (integrable_inv_of_ae_le (by norm_num : (0 : ℝ) < 2⁻¹)
      ((triadicA_witness_diag_ae_half_le (d := d) n).mono fun _ h => h i)
      (integrable_triadicA_witness_diag n i))
    (integrable_triadicB_witness_diag n i)
    (fun ω => inv_coarseA_diag_le_coarseB_diag (witnessField d ω) 0
      (Nat.one_le_pow _ _ (by norm_num)) (fun e _ => witnessField_pos d ω e) i)

/-- **The gap of the witness is positive at every scale**: for any scalar means `a_n, b_n` of
`A_{□_n}`, `B_{□_n}` (the entrywise identities of `p:finite-range`(i)), `a_n − b_n⁻¹ > 0`. -/
theorem witness_gap_pos (hd : 0 < d) (a b : ℕ → ℝ)
    (hab : ∀ n i j,
      ∫ ω, triadicA (witnessField d) (witnessField_pos d) n ω i j ∂(bernoulliEdgeLaw d) =
          a n * (1 : Matrix (Fin d) (Fin d) ℝ) i j ∧
        ∫ ω, triadicB (witnessField d) (witnessField_pos d) n ω i j ∂(bernoulliEdgeLaw d) =
          b n * (1 : Matrix (Fin d) (Fin d) ℝ) i j)
    (n : ℕ) : 0 < a n - (b n)⁻¹ := by
  let i : Fin d := ⟨0, hd⟩
  have ha : a n = ∫ ω, triadicA (witnessField d) (witnessField_pos d) n ω i i
      ∂(bernoulliEdgeLaw d) := by
    have h := (hab n i i).1
    rw [Matrix.one_apply_eq, mul_one] at h
    exact h.symm
  have hb : b n = ∫ ω, triadicB (witnessField d) (witnessField_pos d) n ω i i
      ∂(bernoulliEdgeLaw d) := by
    have h := (hab n i i).2
    rw [Matrix.one_apply_eq, mul_one] at h
    exact h.symm
  have hX := (triadicA_witness_diag_ae_half_le (d := d) n).mono fun _ h => h i
  have hlt := inv_integral_lt_integral_inv (by norm_num : (0 : ℝ) < 2⁻¹) hX
    (integrable_triadicA_witness_diag n i) (triadicA_witness_diag_not_ae_const n i)
  have hle := integral_inv_triadicA_le_integral_triadicB n i
  have hapos : 0 < a n := by
    rw [ha]
    exact lt_of_lt_of_le (by norm_num)
      (le_integral_of_ae_le hX (integrable_triadicA_witness_diag n i))
  have h1 : (a n)⁻¹ < b n := by
    rw [ha, hb]
    exact hlt.trans_le hle
  have hbpos : 0 < b n := lt_trans (inv_pos.2 hapos) h1
  exact sub_pos.2 ((inv_lt_comm₀ hapos hbpos).1 h1)

/-- **`p:finite-range` on the two-point witness, with a positive gap at every scale**: the
conclusion of `frozen_finite_range_fires_on_two_point_law` together with `δ_n > 0` for all `n`. -/
theorem frozen_finite_range_gap_pos_on_two_point_law (hd : 2 ≤ d) :
    ∃ κ C₁ C₂ : ℝ, ∃ a b : ℕ → ℝ, 0 < κ ∧ κ < 1 ∧
      (∀ n, a n ∈ Set.Icc (4 : ℝ)⁻¹ 4 ∧ b n ∈ Set.Icc (4 : ℝ)⁻¹ 4 ∧
        (∀ i j, ∫ ω, triadicA (witnessField d) (witnessField_pos d) n ω i j
            ∂(bernoulliEdgeLaw d) = a n * (1 : Matrix (Fin d) (Fin d) ℝ) i j) ∧
        (∀ i j, ∫ ω, triadicB (witnessField d) (witnessField_pos d) n ω i j
            ∂(bernoulliEdgeLaw d) = b n * (1 : Matrix (Fin d) (Fin d) ℝ) i j) ∧
        0 ≤ a n - (b n)⁻¹ ∧ a n - (b n)⁻¹ ≤ 4) ∧ Antitone a ∧ Antitone b ∧
      (∀ n : ℕ, ⌈Real.logb 3 (C₁ * ((0 : ℝ) + 1))⌉₊ ≤ n →
        a n - (b n)⁻¹ ≤
          C₂ * (3 : ℝ) ^ (-(κ * ((n : ℝ) - ⌈Real.logb 3 (C₁ * ((0 : ℝ) + 1))⌉₊)))) ∧
      ∀ n, 0 < a n - (b n)⁻¹ := by
  obtain ⟨κ, C₁, C₂, a, b, hκ, hκ1, hab, ha, hb, hdec⟩ :=
    frozen_finite_range_fires_on_two_point_law hd
  have hab' : ∀ n i j,
      ∫ ω, triadicA (witnessField d) (witnessField_pos d) n ω i j ∂(bernoulliEdgeLaw d) =
          a n * (1 : Matrix (Fin d) (Fin d) ℝ) i j ∧
        ∫ ω, triadicB (witnessField d) (witnessField_pos d) n ω i j ∂(bernoulliEdgeLaw d) =
          b n * (1 : Matrix (Fin d) (Fin d) ℝ) i j :=
    fun n i j => ⟨(hab n).2.2.1 i j, (hab n).2.2.2.1 i j⟩
  exact ⟨κ, C₁, C₂, a, b, hκ, hκ1, hab, ha, hb, hdec,
    fun n => witness_gap_pos (by omega) a b hab' n⟩

end LatticeHC
