import LatticeHC.Frozen.FiniteRangeRate
import LatticeHC.Frozen.WeakNormInput
import LatticeHC.Support.AppendixA.FiniteRangeTransfer
import LatticeHC.Support.Guards.BernoulliFiniteRange
import LatticeHC.Support.Guards.PositiveModification

/-!
# The finite-range anchors fire on the two-point witness

The frozen anchors `p:finite-range` (`LatticeHC.Frozen.finite_range_rate`) and the weak-norm input
(`LatticeHC.Frozen.weak_norm_input`, displays `e:weak-input-hc` and `e:weak-input`) fire on the
non-degenerate two-point witness: the i.i.d. conductance field with the fair two-point law on
`{2, 1/2}` (`bernoulliEdgeLaw d`), in its pointwise-positive representative `witnessField d`, with
`M = 4` and range `R = 0`.

Every binder of each frozen statement is discharged and the full conclusion is obtained, so the
scalar means `a_n, b_n`, the gap `δ_n = a_n − b_n⁻¹` and the two weak-norm displays are all
instantiated at a law whose coarse-grained matrices genuinely fluctuate
(`unitDiag_two_ne_unitDiag_half`).

* `witnessField_isFiniteRangeLaw`: the witness field is a finite-range law with `M = 4`, `R = 0`,
  transferred from the coordinate field along the almost-sure equality `witnessField d = id`.
* `frozen_finite_range_fires_on_two_point_law`: the conclusion of `p:finite-range` at the witness.
* `frozen_weak_norm_fires_on_two_point_law`: the conclusion of the weak-norm input at the witness,
  with the scalar means supplied by `p:finite-range`.
-/

namespace LatticeHC

open MeasureTheory LatticeProb

open scoped ENNReal

variable {d : ℕ}

/-- The witness field is a finite-range law with `M = 4` and range `0`. -/
theorem witnessField_isFiniteRangeLaw (d : ℕ) :
    IsFiniteRangeLaw d 4 0 (bernoulliEdgeLaw d) (witnessField d) :=
  isFiniteRangeLaw_of_ae_eq (witnessField_ae_eq d) bernoulliEdgeLaw_isFiniteRangeLaw

/-- **`p:finite-range` fires on the two-point witness** (`M = 4`, `R = 0`): scalar decreasing
means in `[1/4, 4]`, a gap in `[0, 4]`, and its geometric decay. -/
theorem frozen_finite_range_fires_on_two_point_law (hd : 2 ≤ d) :
    ∃ κ C₁ C₂ : ℝ, ∃ a b : ℕ → ℝ, 0 < κ ∧ κ < 1 ∧
      (∀ n, a n ∈ Set.Icc (4 : ℝ)⁻¹ 4 ∧ b n ∈ Set.Icc (4 : ℝ)⁻¹ 4 ∧
        (∀ i j, ∫ ω, triadicA (witnessField d) (witnessField_pos d) n ω i j
            ∂(bernoulliEdgeLaw d) = a n * (1 : Matrix (Fin d) (Fin d) ℝ) i j) ∧
        (∀ i j, ∫ ω, triadicB (witnessField d) (witnessField_pos d) n ω i j
            ∂(bernoulliEdgeLaw d) = b n * (1 : Matrix (Fin d) (Fin d) ℝ) i j) ∧
        0 ≤ a n - (b n)⁻¹ ∧ a n - (b n)⁻¹ ≤ 4) ∧ Antitone a ∧ Antitone b ∧
      ∀ n : ℕ, ⌈Real.logb 3 (C₁ * ((0 : ℝ) + 1))⌉₊ ≤ n →
        a n - (b n)⁻¹ ≤
          C₂ * (3 : ℝ) ^ (-(κ * ((n : ℝ) - ⌈Real.logb 3 (C₁ * ((0 : ℝ) + 1))⌉₊))) := by
  obtain ⟨κ, C₁, hκ, hκ1, hrest⟩ := LatticeHC.Frozen.finite_range_rate hd
  obtain ⟨C₂, hC⟩ := hrest 4 (by norm_num)
  obtain ⟨a, b, hab, ha, hb, hdec⟩ := hC 0 le_rfl (bernoulliEdgeLaw d) (witnessField d)
    (witnessField_pos d) (measurable_witnessField d) (witnessField_isFiniteRangeLaw d)
  exact ⟨κ, C₁, C₂, a, b, hκ, hκ1, hab, ha, hb, hdec⟩

/-- **The weak-norm input fires on the two-point witness** (`M = 4`, `R = 0`): with the scalar
means of `p:finite-range`, both displays `e:weak-input-hc` and `e:weak-input` hold. -/
theorem frozen_weak_norm_fires_on_two_point_law (hd : 2 ≤ d) :
    ∃ κ₀ ε₀ C₀ C₁ C₂ C : ℝ, ∃ a b : ℕ → ℝ, 0 < κ₀ ∧ κ₀ ≤ 1 ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧
      (∀ n i j,
        ∫ ω, triadicA (witnessField d) (witnessField_pos d) n ω i j ∂(bernoulliEdgeLaw d) =
            a n * (1 : Matrix (Fin d) (Fin d) ℝ) i j ∧
          ∫ ω, triadicB (witnessField d) (witnessField_pos d) n ω i j ∂(bernoulliEdgeLaw d) =
            b n * (1 : Matrix (Fin d) (Fin d) ℝ) i j) ∧
      (∀ n : ℕ, ⌈Real.logb 3 (C₀ * ((0 : ℝ) + 1))⌉₊ + 4 ≤ n →
        ENNReal.ofReal ((a n - (b n)⁻¹) ^ 2) ≤ ENNReal.ofReal C *
          (∑ k ∈ Finset.Icc ⌈Real.logb 3 (C₀ * ((0 : ℝ) + 1))⌉₊ n,
              ENNReal.ofReal ((3 : ℝ) ^ (-(κ₀ * ((n : ℝ) - k)))) *
                (coarseDeviation (bernoulliEdgeLaw d) (witnessField d) (witnessField_pos d) a b k +
                  ENNReal.ofReal (a k - (b k)⁻¹ - (a n - (b n)⁻¹))) +
            ENNReal.ofReal
              ((3 : ℝ) ^ (-(κ₀ * ((n : ℝ) - ⌈Real.logb 3 (C₀ * ((0 : ℝ) + 1))⌉₊)))))) ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ n₀ : ℕ, ⌈Real.logb 3 (C₀ * ((0 : ℝ) + 1))⌉₊ ≤ n₀ →
        a n₀ - (b n₀)⁻¹ ≤ ε / 4 →
        ∀ (c' : (Edge d → ℝ) → Edge d → ℝ) (hc' : ∀ ω e, 0 < c' ω e),
          (∀ ω e, c' ω e = witnessField d ω e / Real.sqrt (a n₀ / b n₀)) → ∀ a' b' : ℕ → ℝ,
          (∀ n i j,
            ∫ ω, triadicA c' hc' n ω i j ∂(bernoulliEdgeLaw d) =
                a' n * (1 : Matrix (Fin d) (Fin d) ℝ) i j ∧
              ∫ ω, triadicB c' hc' n ω i j ∂(bernoulliEdgeLaw d) =
                b' n * (1 : Matrix (Fin d) (Fin d) ℝ) i j) →
          ∀ n : ℕ, n₀ + ⌈C₁ * Real.log (2 + 4)⌉₊ + 4 ≤ n →
            ENNReal.ofReal (a' n - (b' n)⁻¹) ≤ ENNReal.ofReal C₂ *
              (∑ k ∈ Finset.Icc (n₀ + ⌈C₁ * Real.log (2 + 4)⌉₊) n,
                  ENNReal.ofReal ((3 : ℝ) ^ (-(κ₀ * ((n : ℝ) - k)))) *
                    (coarseDeviation (bernoulliEdgeLaw d) c' hc' a' b' k +
                      ENNReal.ofReal (a' k - (b' k)⁻¹ - (a' n - (b' n)⁻¹))) +
                ENNReal.ofReal ((3 : ℝ) ^ (-(κ₀ *
                  ((n : ℝ) - (n₀ + ⌈C₁ * Real.log (2 + 4)⌉₊ : ℕ)))))) := by
  obtain ⟨κ₀, ε₀, C₀, C₁, C₂, hκ₀, hκ₀1, hε₀, hε₀1, hrest⟩ :=
    LatticeHC.Frozen.weak_norm_input hd
  obtain ⟨C, hC⟩ := hrest 4 (by norm_num)
  obtain ⟨κ, Cf, hκ, hκ1, hf⟩ := LatticeHC.Frozen.finite_range_rate hd
  obtain ⟨Cg, hCg⟩ := hf 4 (by norm_num)
  obtain ⟨a, b, hab, -, -, -⟩ := hCg 0 le_rfl (bernoulliEdgeLaw d) (witnessField d)
    (witnessField_pos d) (measurable_witnessField d) (witnessField_isFiniteRangeLaw d)
  have hmeans : ∀ n i j,
      ∫ ω, triadicA (witnessField d) (witnessField_pos d) n ω i j ∂(bernoulliEdgeLaw d) =
          a n * (1 : Matrix (Fin d) (Fin d) ℝ) i j ∧
        ∫ ω, triadicB (witnessField d) (witnessField_pos d) n ω i j ∂(bernoulliEdgeLaw d) =
          b n * (1 : Matrix (Fin d) (Fin d) ℝ) i j :=
    fun n i j => ⟨(hab n).2.2.1 i j, (hab n).2.2.2.1 i j⟩
  obtain ⟨h1, h2⟩ := hC 0 le_rfl (bernoulliEdgeLaw d) (witnessField d) (witnessField_pos d)
    (measurable_witnessField d) (witnessField_isFiniteRangeLaw d) a b hmeans
  exact ⟨κ₀, ε₀, C₀, C₁, C₂, C, a, b, hκ₀, hκ₀1, hε₀, hε₀1, hmeans, h1, h2⟩

end LatticeHC
