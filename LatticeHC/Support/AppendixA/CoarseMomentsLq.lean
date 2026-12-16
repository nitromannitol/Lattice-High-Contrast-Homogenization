import LatticeHC.Model
import LatticeHC.Support.AppendixA.CoarseDefs
import LatticeHC.Support.AppendixA.CoarseDuality
import LatticeHC.Support.AppendixA.CoarseFirstRecursion
import LatticeHC.Support.AppendixA.CoarseGeometricDecay
import LatticeHC.Support.AppendixA.CoarseMeasurable
import LatticeHC.Support.AppendixA.CoarseMomentBounds
import LatticeHC.Support.AppendixA.CoarseMomentFacts
import LatticeHC.Support.AppendixA.CoarsePermute
import LatticeHC.Support.AppendixA.CoarseReflect
import LatticeHC.Support.AppendixA.CoarseRestrictMeasurable
import LatticeHC.Support.AppendixA.CoarseSandwichNorm
import LatticeHC.Support.AppendixA.CoarseScaling
import LatticeHC.Support.AppendixA.CoarseSideRate
import LatticeHC.Support.AppendixA.CoarseTranslate
import LatticeHC.Support.AppendixA.CoefficientUpper
import LatticeHC.Support.AppendixA.CoefficientUpperB
import LatticeHC.Support.AppendixA.CorrectorField
import LatticeHC.Support.AppendixA.CubeTiling
import LatticeHC.Support.AppendixA.DiffusivityIdentification
import LatticeHC.Support.AppendixA.ExpectedCubeForms
import LatticeHC.Support.AppendixA.FaceWeight
import LatticeHC.Support.AppendixA.FiniteRangeTransfer
import LatticeHC.Support.AppendixA.HarmonicCoordinate
import LatticeHC.Support.AppendixA.HypMoments
import LatticeHC.Support.AppendixA.MeanProduct
import LatticeHC.Support.AppendixA.Sandwich

/-!
# Moments of the coarse-grained matrices

Under a moment bound of order `q ≥ 1` on the conductances, `E‖A_□‖^q` and `E‖B_□‖^q` are at most
`(dM)^q`. The norm `‖A_□‖` is bounded by a sum over directions of
face-weighted means of `c` (`norm_coarseA_le`), and Jensen's inequality in each direction, with the
face weights summing to one, moves the power inside the means.
-/

open MeasureTheory ProbabilityTheory Filter Topology LatticeProb Matrix
open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- The face weights `w_□(e)/L^d`, as elements of `ℝ≥0∞`, sum to one over the edges of the
direction `j`. -/
lemma sum_ofReal_faceWeight_div_eq_one (z : Site d) {L : ℕ} (hL : 1 ≤ L) (j : Fin d) :
    ∑ e ∈ (edgesOf z L).filter (fun e => e.2 = j),
      ENNReal.ofReal (((L : ℝ) ^ d)⁻¹ * faceWeight z L e) = 1 := by
  have hL0 : ((L : ℝ) ^ d) ≠ 0 := by
    have : (0 : ℝ) < L := by exact_mod_cast hL
    positivity
  rw [← ENNReal.ofReal_sum_of_nonneg, ← Finset.mul_sum, sum_faceWeight_eq z hL j,
    inv_mul_cancel₀ hL0, ENNReal.ofReal_one]
  intro e _
  unfold faceWeight
  positivity

/-- Pointwise `L^q` bound: for `q ≥ 1`, the `q`-th power of the sum over directions of the
face-weighted means of a nonnegative `g` is at most `d^{q-1}` times the sum of the face-weighted
means of `g^q` (Jensen in each direction and then over the directions). -/
lemma ofReal_rpow_face_mean_sum_le (z : Site d) {L : ℕ} (hL : 1 ≤ L) {q : ℝ} (hq : 1 ≤ q)
    (g : Edge d → ℝ) (hg : ∀ e, 0 ≤ g e) :
    ENNReal.ofReal (∑ j, ((L : ℝ) ^ d)⁻¹ *
        ∑ e ∈ (edgesOf z L).filter (fun e => e.2 = j), faceWeight z L e * g e) ^ q ≤
      (d : ℝ≥0∞) ^ (q - 1) * ∑ j, ∑ e ∈ (edgesOf z L).filter (fun e => e.2 = j),
        ENNReal.ofReal (((L : ℝ) ^ d)⁻¹ * faceWeight z L e) * ENNReal.ofReal (g e) ^ q := by
  have hLd : (0 : ℝ) ≤ ((L : ℝ) ^ d)⁻¹ := by positivity
  have hw : ∀ e, 0 ≤ faceWeight z L e := fun e => by
    unfold faceWeight
    positivity
  have h1 : ∀ j : Fin d, ENNReal.ofReal (((L : ℝ) ^ d)⁻¹ *
      ∑ e ∈ (edgesOf z L).filter (fun e => e.2 = j), faceWeight z L e * g e) =
      ∑ e ∈ (edgesOf z L).filter (fun e => e.2 = j),
        ENNReal.ofReal (((L : ℝ) ^ d)⁻¹ * faceWeight z L e) * ENNReal.ofReal (g e) := by
    intro j
    rw [ENNReal.ofReal_mul hLd, ENNReal.ofReal_sum_of_nonneg
      (fun e _ => mul_nonneg (hw e) (hg e)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [ENNReal.ofReal_mul (hw e), ENNReal.ofReal_mul hLd, mul_assoc]
  rw [ENNReal.ofReal_sum_of_nonneg fun j _ =>
    mul_nonneg hLd (Finset.sum_nonneg fun e _ => mul_nonneg (hw e) (hg e))]
  simp_rw [h1]
  calc (∑ j : Fin d, ∑ e ∈ (edgesOf z L).filter (fun e => e.2 = j),
        ENNReal.ofReal (((L : ℝ) ^ d)⁻¹ * faceWeight z L e) * ENNReal.ofReal (g e)) ^ q
      ≤ ((Finset.univ : Finset (Fin d)).card : ℝ≥0∞) ^ (q - 1) * ∑ j : Fin d,
        (∑ e ∈ (edgesOf z L).filter (fun e => e.2 = j),
          ENNReal.ofReal (((L : ℝ) ^ d)⁻¹ * faceWeight z L e) * ENNReal.ofReal (g e)) ^ q :=
        ENNReal.rpow_sum_le_const_mul_sum_rpow _ _ hq
    _ ≤ _ := by
        rw [Finset.card_univ, Fintype.card_fin]
        gcongr with j
        exact ENNReal.rpow_arith_mean_le_arith_mean_rpow _ _ _
          (sum_ofReal_faceWeight_div_eq_one z hL j) hq

/-- Integrated `L^q` bound: if `E[g_e^q] ≤ K` for every edge then the `q`-th moment of the sum over
directions of the face-weighted means of `g` is at most `d^q K`. -/
lemma lintegral_rpow_face_mean_sum_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {g : Ω → Edge d → ℝ} {K : ℝ≥0∞} {q : ℝ} (hq : 1 ≤ q) (hg : ∀ ω e, 0 ≤ g ω e)
    (hgm : ∀ e, Measurable fun ω => g ω e)
    (hK : ∀ e, ∫⁻ ω, ENNReal.ofReal (g ω e) ^ q ∂μ ≤ K) (z : Site d) {L : ℕ} (hL : 1 ≤ L) :
    ∫⁻ ω, ENNReal.ofReal (∑ j, ((L : ℝ) ^ d)⁻¹ *
        ∑ e ∈ (edgesOf z L).filter (fun e => e.2 = j), faceWeight z L e * g ω e) ^ q ∂μ ≤
      (d : ℝ≥0∞) ^ q * K := by
  have hmeas : ∀ e, Measurable fun ω => ENNReal.ofReal (g ω e) ^ q := fun e =>
    (ENNReal.measurable_ofReal.comp (hgm e)).pow_const q
  calc ∫⁻ ω, ENNReal.ofReal (∑ j, ((L : ℝ) ^ d)⁻¹ *
        ∑ e ∈ (edgesOf z L).filter (fun e => e.2 = j), faceWeight z L e * g ω e) ^ q ∂μ
      ≤ ∫⁻ ω, (d : ℝ≥0∞) ^ (q - 1) * ∑ j, ∑ e ∈ (edgesOf z L).filter (fun e => e.2 = j),
        ENNReal.ofReal (((L : ℝ) ^ d)⁻¹ * faceWeight z L e) * ENNReal.ofReal (g ω e) ^ q ∂μ :=
        lintegral_mono fun ω => ofReal_rpow_face_mean_sum_le z hL hq (g ω) (hg ω)
    _ = (d : ℝ≥0∞) ^ (q - 1) * ∑ j, ∑ e ∈ (edgesOf z L).filter (fun e => e.2 = j),
        ENNReal.ofReal (((L : ℝ) ^ d)⁻¹ * faceWeight z L e) *
          ∫⁻ ω, ENNReal.ofReal (g ω e) ^ q ∂μ := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith)
          (ENNReal.natCast_ne_top d))]
        congr 1
        rw [lintegral_finsetSum _ fun j _ => Finset.measurable_sum _ fun e _ =>
          (hmeas e).const_mul _]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [lintegral_finsetSum _ fun e _ => (hmeas e).const_mul _]
        exact Finset.sum_congr rfl fun e _ => lintegral_const_mul _ (hmeas e)
    _ ≤ (d : ℝ≥0∞) ^ (q - 1) * ∑ j : Fin d, ∑ e ∈ (edgesOf z L).filter (fun e => e.2 = j),
        ENNReal.ofReal (((L : ℝ) ^ d)⁻¹ * faceWeight z L e) * K := by
        gcongr with j _ e _
        exact hK e
    _ = (d : ℝ≥0∞) ^ q * K := by
        have hj : ∀ j : Fin d, ∑ e ∈ (edgesOf z L).filter (fun e => e.2 = j),
            ENNReal.ofReal (((L : ℝ) ^ d)⁻¹ * faceWeight z L e) * K = K := fun j => by
          rw [← Finset.sum_mul, sum_ofReal_faceWeight_div_eq_one z hL, one_mul]
        have hpow : (d : ℝ≥0∞) ^ q = (d : ℝ≥0∞) ^ (q - 1) * (d : ℝ≥0∞) := by
          conv_lhs => rw [show q = (q - 1) + 1 by ring]
          rw [ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one, ENNReal.rpow_one]
        rw [Finset.sum_congr rfl fun j _ => hj j, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, hpow, mul_assoc]

/-- **`L^q` bound for the coarse-grained matrices.** Under a moment bound of order `q ≥ 1`,
`E‖A_□‖^q ≤ (dM)^q` and `E‖B_□‖^q ≤ (dM)^q`. Route: `‖A_□‖ ≤ Σ_j Λ_j` where `Λ_j` is the
face-weighted mean of the `c_e` (weights `w_□(e)/L^d` sum to one in each direction,
`sum_faceWeight_eq`), so `Λ_j^q ≤` the weighted mean of `c_e^q` (Jensen) and
`(Σ_j Λ_j)^q ≤ d^{q-1} Σ_j Λ_j^q`; for `B` use `c_e⁻¹`. -/
theorem lintegral_norm_coarse_pow_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M q : ℝ} {c : Ω → Edge d → ℝ} (hc : ∀ ω e, 0 < c ω e)
    (hcm : ∀ e, Measurable fun ω => c ω e) (hmom : MomentBound μ c M q) (hq : 1 ≤ q)
    (z : Site d) {L : ℕ} (hL : 1 ≤ L) :
    ∫⁻ ω, ENNReal.ofReal ‖coarseA (c ω) z L (fun e _ => hc ω e)‖ ^ q ∂μ ≤
        ENNReal.ofReal (d * M) ^ q ∧
      ∫⁻ ω, ENNReal.ofReal ‖coarseB (c ω) z L (fun e _ => hc ω e)‖ ^ q ∂μ ≤
        ENNReal.ofReal (d * M) ^ q := by
  have hM : ENNReal.ofReal (d * M) ^ q = (d : ℝ≥0∞) ^ q * ENNReal.ofReal M ^ q := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg d), ENNReal.ofReal_natCast,
      ENNReal.mul_rpow_of_nonneg _ _ (by linarith)]
  have hq0 : 0 ≤ q := by linarith
  rw [hM]
  constructor
  · calc ∫⁻ ω, ENNReal.ofReal ‖coarseA (c ω) z L (fun e _ => hc ω e)‖ ^ q ∂μ
        ≤ ∫⁻ ω, ENNReal.ofReal (∑ j, ((L : ℝ) ^ d)⁻¹ *
            ∑ e ∈ (edgesOf z L).filter (fun e => e.2 = j), faceWeight z L e * c ω e) ^ q ∂μ :=
          lintegral_mono fun ω => ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
            (norm_coarseA_le (c ω) z L fun e _ => hc ω e)) hq0
      _ ≤ (d : ℝ≥0∞) ^ q * ENNReal.ofReal M ^ q :=
          lintegral_rpow_face_mean_sum_le hq (fun ω e => (hc ω e).le) hcm
            (fun e => (hmom e).1) z hL
  · have hK : ∀ e, ∫⁻ ω, ENNReal.ofReal (c ω e)⁻¹ ^ q ∂μ ≤ ENNReal.ofReal M ^ q := fun e => by
      refine le_of_eq_of_le (lintegral_congr fun ω => ?_) (hmom e).2
      rw [ENNReal.ofReal_inv_of_pos (hc ω e), ENNReal.inv_rpow, ENNReal.rpow_neg]
    calc ∫⁻ ω, ENNReal.ofReal ‖coarseB (c ω) z L (fun e _ => hc ω e)‖ ^ q ∂μ
        ≤ ∫⁻ ω, ENNReal.ofReal (∑ j, ((L : ℝ) ^ d)⁻¹ *
            ∑ e ∈ (edgesOf z L).filter (fun e => e.2 = j),
              faceWeight z L e * (c ω e)⁻¹) ^ q ∂μ :=
          lintegral_mono fun ω => ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
            (norm_coarseB_le (c ω) z L fun e _ => hc ω e)) hq0
      _ ≤ (d : ℝ≥0∞) ^ q * ENNReal.ofReal M ^ q :=
          lintegral_rpow_face_mean_sum_le hq (fun ω e => inv_nonneg.mpr (hc ω e).le)
            (fun e => (hcm e).inv) hK z hL

end LatticeHC

end
