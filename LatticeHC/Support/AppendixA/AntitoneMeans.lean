import LatticeHC.Model
import LatticeHC.Support.AppendixA.CoarseDefs
import LatticeHC.Support.AppendixA.CoarseDuality
import LatticeHC.Support.AppendixA.CoarseEntryIntegrable
import LatticeHC.Support.AppendixA.CoarseFirstRecursion
import LatticeHC.Support.AppendixA.CoarseGeometricDecay
import LatticeHC.Support.AppendixA.CoarseLaw
import LatticeHC.Support.AppendixA.CoarseMeasurable
import LatticeHC.Support.AppendixA.CoarseMomentBounds
import LatticeHC.Support.AppendixA.CoarseMomentFacts
import LatticeHC.Support.AppendixA.CoarseMomentsLq
import LatticeHC.Support.AppendixA.CoarsePermute
import LatticeHC.Support.AppendixA.CoarseReflect
import LatticeHC.Support.AppendixA.CoarseRestrictMeasurable
import LatticeHC.Support.AppendixA.CoarseSandwichNorm
import LatticeHC.Support.AppendixA.CoarseScaling
import LatticeHC.Support.AppendixA.CoarseSideRate
import LatticeHC.Support.AppendixA.CoarseTranslate
import LatticeHC.Support.AppendixA.CoefficientUpper
import LatticeHC.Support.AppendixA.CoefficientUpperB
import LatticeHC.Support.AppendixA.CorrectorCurl
import LatticeHC.Support.AppendixA.CorrectorDiv
import LatticeHC.Support.AppendixA.CorrectorField
import LatticeHC.Support.AppendixA.CorrectorMean
import LatticeHC.Support.AppendixA.CorrectorPackage
import LatticeHC.Support.AppendixA.CubeTiling
import LatticeHC.Support.AppendixA.DiffusivityIdentification
import LatticeHC.Support.AppendixA.DirichletHarmonic
import LatticeHC.Support.AppendixA.ExpectedCubeForms
import LatticeHC.Support.AppendixA.FaceWeight
import LatticeHC.Support.AppendixA.FiniteRangeTransfer
import LatticeHC.Support.AppendixA.HarmonicCoordinate
import LatticeHC.Support.AppendixA.HypMoments
import LatticeHC.Support.AppendixA.MeanProduct
import LatticeHC.Support.AppendixA.PartitionAverageA
import LatticeHC.Support.AppendixA.PartitionAverageB
import LatticeHC.Support.AppendixA.Sandwich
import LatticeHC.Support.AppendixA.UniverseReduction

/-!
# The means of the coarse-grained matrices decrease along triadic scales

`a(3^n)` and `b(3^n)` are nonincreasing in `n` (AK25 (2.97), proof of `p:finite-range`):
`A_{□_n}` is at most the average of the matrices of its children, and every child has the same
mean. The dimension is at least one; in dimension zero the hypotheses are vacuous and the statement
fails.
-/

universe u

open MeasureTheory ProbabilityTheory Filter Topology LatticeProb Matrix
open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- **Averaging inequality for means.** If `F` is almost surely at most `N⁻¹` times a finite sum
of integrable variables `G y`, `y ∈ S`, with `|S| = N ≠ 0`, `E F = α` and `E G y = β` for all
`y`, then `α ≤ β`. -/
lemma mean_le_of_le_avg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ι : Type*} {F : Ω → ℝ} {G : ι → Ω → ℝ} {S : Finset ι}
    {N α β : ℝ}
    (hF : Integrable F μ) (hG : ∀ y ∈ S, Integrable (G y) μ)
    (hle : ∀ ω, F ω ≤ N⁻¹ * ∑ y ∈ S, G y ω) (hα : ∫ ω, F ω ∂μ = α)
    (hβ : ∀ y ∈ S, ∫ ω, G y ω ∂μ = β) (hS : (S.card : ℝ) = N) (hN : N ≠ 0) :
    α ≤ β := by
  have hint : Integrable (fun ω => N⁻¹ * ∑ y ∈ S, G y ω) μ :=
    (integrable_finsetSum S hG).const_mul _
  have h := integral_mono hF hint hle
  rw [integral_const_mul, integral_finsetSum S hG, Finset.sum_congr rfl hβ, Finset.sum_const,
    nsmul_eq_mul, hS, ← mul_assoc, inv_mul_cancel₀ hN, one_mul, hα] at h
  exact h

/-- The number of children at scale `k` of a cube of scale `n` is `(3 ^ (n - k)) ^ d`. -/
lemma card_children (k n : ℕ) :
    ((Fintype.piFinset fun _ : Fin d => Finset.range (3 ^ (n - k))).card : ℝ) =
      (3 : ℝ) ^ (d * (n - k)) := by
  rw [Fintype.card_piFinset]
  simp [← pow_mul, mul_comm]

/-- **The means decrease along the triadic scales** when `d ≥ 1`: `a(3^n) ≤ a(3^k)` and
`b(3^n) ≤ b(3^k)` for `k ≤ n`. -/
lemma coarse_means_le_of_le (hd : 1 ≤ d) {M : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {c : Ω → Edge d → ℝ} (hc : ∀ ω e, 0 < c ω e)
    (hcm : ∀ e, Measurable fun ω => c ω e) (hmom : MomentBound μ c M 1) {a b : ℕ → ℝ}
    (hab : CubeMeans μ c hc a b) {k n : ℕ} (hkn : k ≤ n) :
    a (3 ^ n) ≤ a (3 ^ k) ∧ b (3 ^ n) ≤ b (3 ^ k) := by
  set i : Fin d := ⟨0, hd⟩ with hi
  have hk : 1 ≤ 3 ^ k := Nat.one_le_pow _ _ (by norm_num)
  have hn : 1 ≤ 3 ^ n := Nat.one_le_pow _ _ (by norm_num)
  have hN : ((3 : ℝ) ^ (d * (n - k))) ≠ 0 := by positivity
  have hS := card_children (d := d) k n
  constructor
  · refine mean_le_of_le_avg (F := fun ω => coarseA (c ω) 0 (3 ^ n) (fun e _ => hc ω e) i i)
      (G := fun (y : Fin d → ℕ) ω =>
        coarseA (c ω) (fun j => (3 ^ k * y j : ℤ)) (3 ^ k) (fun e _ => hc ω e) i i)
      (integrable_coarse_entry hc hcm hmom 0 i i).1
      (fun y _ => (integrable_coarse_entry hc hcm hmom _ i i).1) (fun ω => ?_)
      (by simpa using (hab 0 (3 ^ n) hn i i).1)
      (fun y _ => by simpa using (hab _ (3 ^ k) hk i i).1) hS hN
    have h := dotProduct_coarseA_le_avg (c ω) (hc ω) hkn (Pi.single i (1 : ℝ))
    simpa using h
  · refine mean_le_of_le_avg (F := fun ω => coarseB (c ω) 0 (3 ^ n) (fun e _ => hc ω e) i i)
      (G := fun (y : Fin d → ℕ) ω =>
        coarseB (c ω) (fun j => (3 ^ k * y j : ℤ)) (3 ^ k) (fun e _ => hc ω e) i i)
      (integrable_coarse_entry hc hcm hmom 0 i i).2
      (fun y _ => (integrable_coarse_entry hc hcm hmom _ i i).2) (fun ω => ?_)
      (by simpa using (hab 0 (3 ^ n) hn i i).2)
      (fun y _ => by simpa using (hab _ (3 ^ k) hk i i).2) hS hN
    have h := dotProduct_coarseB_le_avg (c ω) (hc ω) hkn (Pi.single i (1 : ℝ))
    simpa using h

/-- **The means decrease along the triadic scales** (paper: `(2.97)` of AK25 and the proof of
`p:finite-range`).
Route: `dotProduct_coarseA_le_avg` with `k = n`, `n + 1`, `p = e_0`: `A_{□_{n+1}}` is at
most the average of the `3^d` translates `3^n y + □_n`; take expectations, each translate has
mean `a(3^n)` (`CubeMeans`), and integrability is `integrable_coarse_entry`. Same for `B`. -/
theorem antitone_triadic_means (hd : 1 ≤ d) {M : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {c : Ω → Edge d → ℝ} (hc : ∀ ω e, 0 < c ω e)
    (hcm : ∀ e, Measurable fun ω => c ω e) (hmom : MomentBound μ c M 1) {a b : ℕ → ℝ}
    (hab : CubeMeans μ c hc a b) :
    Antitone (fun n : ℕ => a (3 ^ n)) ∧ Antitone (fun n : ℕ => b (3 ^ n)) := by
  exact ⟨fun m n hmn => (coarse_means_le_of_le hd hc hcm hmom hab hmn).1,
    fun m n hmn => (coarse_means_le_of_le hd hc hcm hmom hab hmn).2⟩

end LatticeHC

end
