import LatticeHC.Model
import LatticeHC.Support.Guards.TwoPointCylinder
import LatticeHC.Support.Guards.WitnessCoarseConst

/-!
# The coarse-grained matrices of the witness fluctuate at every scale

For every scale `k` and every choice of centring scalars `a_k, b_k`, the variance
`v_k = E ‖X_{□_k} − diag(a_k Id, b_k Id)‖²` (`coarseDeviation`) of the two-point witness field is at
least `(3/4)² · 2^{−|E(□_k)|} > 0`, where `|E(□_k)|` is the number of edges of the triadic cube
`□_k`.

On the configuration where every edge of `□_k` carries `2` (respectively `1/2`), which has
probability `2^{−|E(□_k)|}` and lies in the positive cone up to a null set, the matrix `A_{□_k}` is
`2 • Id` (respectively `2⁻¹ • Id`), and one of `|2 − a_k|`, `|1/2 − a_k|` is at least `3/4`.

This holds for all `k`: the right-hand sides of the weak-norm displays `e:weak-input-hc`,
`e:weak-input` are not identically zero on the witness family.
-/

namespace LatticeHC

open MeasureTheory LatticeProb

open scoped ENNReal Matrix.Norms.L2Operator

variable {d : ℕ}

/-- **Lower bound on the variance of the witness at scale `k`**: for every centring `a_k, b_k`,
`v_k ≥ (3/4)² · 2^{−|E(□_k)|}`. -/
theorem coarseDeviation_witness_ge (hd : 0 < d) (a b : ℕ → ℝ) (k : ℕ) :
    ENNReal.ofReal (3 / 4) ^ 2 * (2⁻¹ : ℝ≥0∞) ^ (edgesOf (0 : Site d) (3 ^ k)).card ≤
      coarseDeviation (bernoulliEdgeLaw d) (witnessField d) (witnessField_pos d) a b k := by
  have key : ∀ t : ℝ, 0 < t → twoPointLaw {t} = 2⁻¹ → 3 / 4 ≤ |t - a k| →
      ENNReal.ofReal (3 / 4) ^ 2 * (2⁻¹ : ℝ≥0∞) ^ (edgesOf (0 : Site d) (3 ^ k)).card ≤
        coarseDeviation (bernoulliEdgeLaw d) (witnessField d) (witnessField_pos d) a b k := by
    intro t htpos ht hdist
    set S := edgesOf (0 : Site d) (3 ^ k) with hS
    set P : Set (Edge d → ℝ) := posCone fun (ω : Edge d → ℝ) (e : Edge d) => ω e with hP
    set E := constCylinder S t ∩ P with hE
    have hEm : MeasurableSet E :=
      (measurableSet_constCylinder S t).inter (measurableSet_posCone fun e => measurable_pi_apply e)
    have hμE : bernoulliEdgeLaw d E = (2⁻¹ : ℝ≥0∞) ^ S.card := by
      rw [hE, measure_inter_conull bernoulliEdgeLaw_posCone_compl,
        bernoulliEdgeLaw_constCylinder S ht]
    have hpt : ∀ ω ∈ E, ENNReal.ofReal (3 / 4) ^ 2 ≤
        ENNReal.ofReal (max
          ‖triadicA (witnessField d) (witnessField_pos d) k ω -
            a k • (1 : Matrix (Fin d) (Fin d) ℝ)‖
          ‖triadicB (witnessField d) (witnessField_pos d) k ω -
            b k • (1 : Matrix (Fin d) (Fin d) ℝ)‖) ^ 2 := by
      intro ω hω
      obtain ⟨hcyl, hpos⟩ := hω
      have hω' : ∀ e ∈ S, ω e = t := mem_constCylinder_iff.1 hcyl
      have hpos' : ∀ e, 0 < ω e := hpos
      have hA : triadicA (witnessField d) (witnessField_pos d) k ω =
          t • (1 : Matrix (Fin d) (Fin d) ℝ) :=
        coarseA_witnessField_of_const hpos' (Nat.one_le_pow _ _ (by norm_num)) htpos hω'
      have h1 : |t - a k| ≤
          ‖triadicA (witnessField d) (witnessField_pos d) k ω -
            a k • (1 : Matrix (Fin d) (Fin d) ℝ)‖ := by
        have h := abs_diag_sub_le_opNorm_sub_smul_one
          (triadicA (witnessField d) (witnessField_pos d) k ω) (a k) ⟨0, hd⟩
        have hent :
            triadicA (witnessField d) (witnessField_pos d) k ω ⟨0, hd⟩ ⟨0, hd⟩ = t := by
          rw [hA, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
        rwa [hent] at h
      have h2 : (3 / 4 : ℝ) ≤ max
          ‖triadicA (witnessField d) (witnessField_pos d) k ω -
            a k • (1 : Matrix (Fin d) (Fin d) ℝ)‖
          ‖triadicB (witnessField d) (witnessField_pos d) k ω -
            b k • (1 : Matrix (Fin d) (Fin d) ℝ)‖ :=
        le_max_of_le_left (hdist.trans h1)
      exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal h2) 2
    calc ENNReal.ofReal (3 / 4) ^ 2 * (2⁻¹ : ℝ≥0∞) ^ S.card
        = ENNReal.ofReal (3 / 4) ^ 2 * bernoulliEdgeLaw d E := by rw [hμE]
      _ = ∫⁻ ω, E.indicator (fun _ => ENNReal.ofReal (3 / 4) ^ 2) ω ∂(bernoulliEdgeLaw d) :=
          (lintegral_indicator_const hEm _).symm
      _ ≤ coarseDeviation (bernoulliEdgeLaw d) (witnessField d) (witnessField_pos d) a b k := by
          unfold coarseDeviation
          refine lintegral_mono fun ω => ?_
          by_cases hω : ω ∈ E
          · rw [Set.indicator_of_mem hω]
            exact hpt ω hω
          · rw [Set.indicator_of_notMem hω]
            exact zero_le
  rcases le_max_iff.1 (three_quarters_le_max_abs_two_half (a k)) with hdist | hdist
  · exact key 2 (by norm_num) twoPointLaw_singleton_two hdist
  · exact key 2⁻¹ (by norm_num) twoPointLaw_singleton_half hdist

/-- **The witness variance is positive at every scale**, for every centring: `v_k > 0`. -/
theorem coarseDeviation_witness_pos (hd : 0 < d) (a b : ℕ → ℝ) (k : ℕ) :
    0 < coarseDeviation (bernoulliEdgeLaw d) (witnessField d) (witnessField_pos d) a b k :=
  lt_of_lt_of_le
    (ENNReal.mul_pos (pow_ne_zero _ (ENNReal.ofReal_pos.2 (by norm_num)).ne')
      (pow_ne_zero _ (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top).ne'))
    (coarseDeviation_witness_ge hd a b k)

/-- The witness variance is nonzero at every scale, for every centring. -/
theorem coarseDeviation_witness_ne_zero (hd : 0 < d) (a b : ℕ → ℝ) (k : ℕ) :
    coarseDeviation (bernoulliEdgeLaw d) (witnessField d) (witnessField_pos d) a b k ≠ 0 :=
  (coarseDeviation_witness_pos hd a b k).ne'

end LatticeHC
