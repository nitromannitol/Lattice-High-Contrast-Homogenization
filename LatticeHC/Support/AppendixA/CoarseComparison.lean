import LatticeHC.Model
import LatticeHC.Support.AppendixA.AntitoneMeans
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
import LatticeHC.Support.AppendixA.DeviationBound
import LatticeHC.Support.AppendixA.DiffusivityIdentification
import LatticeHC.Support.AppendixA.DirichletHarmonic
import LatticeHC.Support.AppendixA.EffectivePositive
import LatticeHC.Support.AppendixA.EffectiveUpper
import LatticeHC.Support.AppendixA.ExpectedCubeForms
import LatticeHC.Support.AppendixA.FaceWeight
import LatticeHC.Support.AppendixA.FiniteRangeTransfer
import LatticeHC.Support.AppendixA.HarmonicCoordinate
import LatticeHC.Support.AppendixA.HypMoments
import LatticeHC.Support.AppendixA.MeanProduct
import LatticeHC.Support.AppendixA.MeanTiles
import LatticeHC.Support.AppendixA.PartitionAverageA
import LatticeHC.Support.AppendixA.PartitionAverageB
import LatticeHC.Support.AppendixA.Sandwich
import LatticeHC.Support.AppendixA.ScalarMeans
import LatticeHC.Support.AppendixA.UniverseReduction

/-!
# Comparison of the coarse-grained matrices of two fields

If `‖c_e/c'_e − 1‖_q + ‖c'_e/c_e − 1‖_q ≤ η` on every edge, then on every cube of side `L` the
coarse-grained matrices of `c` and `c'` differ in mean by at most `C L^{d/q} η` (proof of
`p:coarse`): bound the ratios on the cube by `1 + D` with `D` the `ℓ^q` sum of the edge deviations,
use the monotonicity and homogeneity of `A_□`, `B_□` in the conductances, and Hölder's inequality.
-/

universe u

open MeasureTheory ProbabilityTheory Filter Topology LatticeProb Matrix
open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- The number of edges of the cube `z + {0,…,L}^d` is at most `d (L+1)^d`. -/
lemma card_edgesOf_le (z : Site d) (L : ℕ) : (edgesOf z L).card ≤ d * (L + 1) ^ d := by
  calc (edgesOf z L).card ≤ ((latticeCube z L) ×ˢ (Finset.univ : Finset (Fin d))).card :=
        Finset.card_filter_le _ _
    _ = d * (L + 1) ^ d := by
        rw [Finset.card_product, latticeCube, card_qbox, Finset.card_univ, Fintype.card_fin]
        ring

/-- The operator norms of `A_□(c)` and `B_□(c)` of a measurable positive field are measurable. -/
lemma measurable_norm_coarse {Ω : Type*} [MeasurableSpace Ω] {c : Ω → Edge d → ℝ}
    (hc : ∀ ω e, 0 < c ω e) (hcm : ∀ e, Measurable fun ω => c ω e) (z : Site d) (L : ℕ) :
    Measurable (fun ω => ‖coarseA (c ω) z L (fun e _ => hc ω e)‖) ∧
      Measurable (fun ω => ‖coarseB (c ω) z L (fun e _ => hc ω e)‖) := by
  have hrestr : Measurable fun ω => fun e : edgesOf z L => c ω e.1 :=
    measurable_pi_lambda _ fun e => hcm e.1
  constructor
  · refine measurable_norm_of_measurable_entries fun i j => ?_
    have heq : (fun ω => coarseA (c ω) z L (fun e _ => hc ω e) i j) =
        fun ω => coarseAR z L (fun e : edgesOf z L => c ω e.1) i j :=
      funext fun ω => by rw [coarseA_eq_coarseAR (c ω) (hc ω) z L]
    rw [heq]
    exact (measurable_coarseAR z L i j).comp hrestr
  · refine measurable_norm_of_measurable_entries fun i j => ?_
    have heq : (fun ω => coarseB (c ω) z L (fun e _ => hc ω e) i j) =
        fun ω => coarseBR z L (fun e : edgesOf z L => c ω e.1) i j :=
      funext fun ω => by rw [coarseB_eq_coarseBR (c ω) (hc ω) z L]
    rw [heq]
    exact (measurable_coarseBR z L i j).comp hrestr

/-- If `|c_e/c'_e - 1| + |c'_e/c_e - 1| ≤ D` on the edges of `□` then
`‖X(c) - X(c')‖ ≤ D ‖X(c')‖` for `X = A_□, B_□`. -/
lemma coarse_sub_norm_le_of_dev (c c' : Edge d → ℝ) (z : Site d) (L : ℕ)
    (hc : ∀ e ∈ edgesOf z L, 0 < c e) (hc' : ∀ e ∈ edgesOf z L, 0 < c' e) {D : ℝ}
    (hD : 0 ≤ D) (hdev : ∀ e ∈ edgesOf z L, |c e / c' e - 1| + |c' e / c e - 1| ≤ D) :
    ‖coarseA c z L hc - coarseA c' z L hc'‖ ≤ D * ‖coarseA c' z L hc'‖ ∧
      ‖coarseB c z L hc - coarseB c' z L hc'‖ ≤ D * ‖coarseB c' z L hc'‖ := by
  have h := coarse_sub_norm_le_of_ratio c c' z L hc hc' (Γ := 1 + D) (by linarith)
    (fun e he => ?_) (fun e he => ?_)
  · simpa using h
  · have h1 : c e / c' e ≤ 1 + D := by
      have := le_abs_self (c e / c' e - 1)
      have := abs_nonneg (c' e / c e - 1)
      linarith [hdev e he]
    rw [div_le_iff₀ (hc' e he)] at h1
    linarith
  · have h1 : c' e / c e ≤ 1 + D := by
      have := le_abs_self (c' e / c e - 1)
      have := abs_nonneg (c e / c' e - 1)
      linarith [hdev e he]
    rw [div_le_iff₀ (hc e he)] at h1
    linarith

/-- **Hölder and Jensen for a product.** On a probability space, for `q ≥ 2`,
`E[D K] ≤ (E D^q)^{1/q} (E K²)^{1/2}` (Hölder with the exponents `q`, `q/(q-1) ≤ 2`, and
monotonicity of the `L^p` norms). -/
lemma lintegral_ofReal_mul_le_rpow_mul_sqrt {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {q : ℝ} (hq : 2 ≤ q) {D K : Ω → ℝ} (hD : Measurable D)
    (hK : Measurable K) (hK0 : ∀ ω, 0 ≤ K ω) :
    ∫⁻ ω, ENNReal.ofReal (D ω) * ENNReal.ofReal (K ω) ∂μ ≤
      (∫⁻ ω, ENNReal.ofReal (D ω) ^ q ∂μ) ^ (1 / q) *
        (∫⁻ ω, ENNReal.ofReal (K ω) ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := by
  have hq1 : 1 < q := by linarith
  have hconj := Real.HolderConjugate.conjExponent hq1
  set q' := q.conjExponent with hq'
  have hq'1 : 1 < q' := hconj.symm.lt
  have hq'2 : q' ≤ 2 := by
    rw [hq', Real.conjExponent, div_le_iff₀ (by linarith)]
    linarith
  refine (ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj
    (ENNReal.measurable_ofReal.comp hD).aemeasurable
    (ENNReal.measurable_ofReal.comp hK).aemeasurable).trans ?_
  refine mul_le_mul' le_rfl ?_
  have hnorm : ∀ (r : ℝ), 0 < r → eLpNorm K (ENNReal.ofReal r) μ =
      (∫⁻ ω, ENNReal.ofReal (K ω) ^ r ∂μ) ^ (1 / r) := fun r hr => by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hr) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hr.le]
    simp_rw [Real.enorm_of_nonneg (hK0 _)]
  show (∫⁻ ω, ENNReal.ofReal (K ω) ^ q' ∂μ) ^ (1 / q') ≤ _
  rw [← hnorm q' (by linarith), ← hnorm 2 (by norm_num)]
  exact eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hq'2)
    hK.aestronglyMeasurable

/-- **Minkowski for the two ratio deviations.** If `‖a‖_q + ‖b‖_q ≤ η` then
`E(|a| + |b|)^q ≤ η^q`. -/
lemma lintegral_ofReal_abs_add_abs_rpow_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {a b : Ω → ℝ} {q η : ℝ} (hq : 1 ≤ q) (ha : Measurable a) (hb : Measurable b)
    (h : eLpNorm a (ENNReal.ofReal q) μ + eLpNorm b (ENNReal.ofReal q) μ ≤ ENNReal.ofReal η) :
    ∫⁻ ω, ENNReal.ofReal (|a ω| + |b ω|) ^ q ∂μ ≤ ENNReal.ofReal η ^ q := by
  have hq0 : 0 < q := by linarith
  have hmin : eLpNorm (fun ω => |a ω| + |b ω|) (ENNReal.ofReal q) μ ≤ ENNReal.ofReal η := by
    refine le_trans ?_ h
    have h1 := eLpNorm_add_le (μ := μ) (p := ENNReal.ofReal q)
      (f := fun ω => ‖a ω‖) (g := fun ω => ‖b ω‖) ha.norm.aestronglyMeasurable
      hb.norm.aestronglyMeasurable (by simpa using hq)
    rw [eLpNorm_norm, eLpNorm_norm] at h1
    exact h1
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hq0) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hq0.le] at hmin
  have h2 := ENNReal.rpow_le_rpow hmin hq0.le
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one] at h2
  refine le_trans (le_of_eq (lintegral_congr fun ω => ?_)) h2
  rw [Real.enorm_of_nonneg (by positivity)]

/-- **Comparison of the coarse-grained matrices of `c` and `c'`** (proof of `p:coarse`). If
`‖c_e/c'_e - 1‖_q + ‖c'_e/c_e - 1‖_q ≤ η` on every edge, then on every cube of side `L`,
`E‖A_□(c) - A_□(c')‖ + E‖B_□(c) - B_□(c')‖ ≤ C L^{d/q} η`, with `C = C(d, M)` for `M`-bounded
moments of order `2` of `c'`. Route: `Γ = max_{e ⊂ □}` of the two ratios, `c ≤ Γ c'`, `c' ≤ Γ c`
on `□`; `coarse_sub_norm_le_of_ratio` gives `‖X(c) - X(c')‖ ≤ (Γ - 1)‖X(c')‖` for
`X = A, B`; Hölder with exponents `q`, `q/(q-1) ≤ 2` (`ENNReal.lintegral_mul_le_Lp_mul_Lq`);
`‖Γ - 1‖_q ≤ (#edges)^{1/q} η` (union bound, `#edges ≤ d 2^d L^d`) and
`E‖X(c')‖² ≤ (dM)²` (`lintegral_norm_coarse_pow_le` with `q = 2`). -/
theorem coarse_comparison (hd : 1 ≤ d) (M : ℝ) (hM : 1 ≤ M) (q : ℝ) (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (c c' : Ω → Edge d → ℝ) (hc : ∀ ω e, 0 < c ω e) (hc' : ∀ ω e, 0 < c' ω e),
      (∀ e, Measurable fun ω => c ω e) → (∀ e, Measurable fun ω => c' ω e) →
      MomentBound μ c' M 2 → ∀ η : ℝ, 0 ≤ η →
      (∀ e, eLpNorm (fun ω => c ω e / c' ω e - 1) (ENNReal.ofReal q) μ +
          eLpNorm (fun ω => c' ω e / c ω e - 1) (ENNReal.ofReal q) μ ≤ ENNReal.ofReal η) →
      ∀ (z : Site d) (L : ℕ), 1 ≤ L →
        ∫⁻ ω, ‖coarseA (c ω) z L (fun e _ => hc ω e) - coarseA (c' ω) z L (fun e _ => hc' ω e)‖ₑ
            ∂μ +
          ∫⁻ ω, ‖coarseB (c ω) z L (fun e _ => hc ω e) - coarseB (c' ω) z L (fun e _ => hc' ω e)‖ₑ
            ∂μ ≤ ENNReal.ofReal (C * (L : ℝ) ^ ((d : ℝ) / q) * η) := by
  have hq0 : 0 < q := by linarith
  refine ⟨2 * ((d : ℝ) * 2 ^ d) ^ (1 / q) * (d * M), by positivity, ?_⟩
  intro Ω _ μ _ c c' hc hc' hcm hcm' hmom η hη hdev z L hL
  set dev : Edge d → Ω → ℝ := fun e ω => |c ω e / c' ω e - 1| + |c' ω e / c ω e - 1| with hdevdef
  have hdev_meas : ∀ e, Measurable (dev e) := fun e =>
    ((((hcm e).div (hcm' e)).sub_const 1).abs).add ((((hcm' e).div (hcm e)).sub_const 1).abs)
  have hdev0 : ∀ e ω, 0 ≤ dev e ω := fun e ω => by positivity
  set S : Ω → ℝ := fun ω => ∑ e ∈ edgesOf z L, dev e ω ^ q with hSdef
  set D : Ω → ℝ := fun ω => S ω ^ (1 / q) with hDdef
  have hS0 : ∀ ω, 0 ≤ S ω := fun ω =>
    Finset.sum_nonneg fun e _ => Real.rpow_nonneg (hdev0 e ω) q
  have hD0 : ∀ ω, 0 ≤ D ω := fun ω => Real.rpow_nonneg (hS0 ω) _
  have hS_meas : Measurable S := Finset.measurable_sum _ fun e _ => (hdev_meas e).pow_const q
  have hD_meas : Measurable D := hS_meas.pow_const _
  have hdevD : ∀ ω, ∀ e ∈ edgesOf z L, dev e ω ≤ D ω := fun ω e he => by
    have h1 : dev e ω ^ q ≤ S ω :=
      Finset.single_le_sum (f := fun e => dev e ω ^ q) (fun e _ => Real.rpow_nonneg (hdev0 e ω) q)
        he
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (hdev0 e ω) q) h1 (by positivity : 0 ≤ 1 / q)
    rwa [← Real.rpow_mul (hdev0 e ω), mul_one_div_cancel hq0.ne', Real.rpow_one] at h2
  -- the first moment of order `q` of `D`
  have hDq : ∀ ω, ENNReal.ofReal (D ω) ^ q = ∑ e ∈ edgesOf z L, ENNReal.ofReal (dev e ω) ^ q :=
    fun ω => by
      rw [ENNReal.ofReal_rpow_of_nonneg (hD0 ω) hq0.le, hDdef]
      dsimp only
      rw [← Real.rpow_mul (hS0 ω), one_div_mul_cancel hq0.ne', Real.rpow_one, hSdef]
      dsimp only
      rw [ENNReal.ofReal_sum_of_nonneg fun e _ => Real.rpow_nonneg (hdev0 e ω) q]
      exact Finset.sum_congr rfl fun e _ => (ENNReal.ofReal_rpow_of_nonneg (hdev0 e ω) hq0.le).symm
  have hint_D : ∫⁻ ω, ENNReal.ofReal (D ω) ^ q ∂μ ≤
      ((edgesOf z L).card : ℝ≥0∞) * ENNReal.ofReal η ^ q := by
    simp_rw [hDq]
    rw [lintegral_finsetSum (f := fun e ω => ENNReal.ofReal (dev e ω) ^ q) _ fun e _ =>
      (ENNReal.measurable_ofReal.comp (hdev_meas e)).pow_const q]
    calc ∑ e ∈ edgesOf z L, ∫⁻ ω, ENNReal.ofReal (dev e ω) ^ q ∂μ
        ≤ ∑ e ∈ edgesOf z L, ENNReal.ofReal η ^ q := Finset.sum_le_sum fun e _ =>
          lintegral_ofReal_abs_add_abs_rpow_le (by linarith) (((hcm e).div (hcm' e)).sub_const 1)
            (((hcm' e).div (hcm e)).sub_const 1) (hdev e)
      _ = ((edgesOf z L).card : ℝ≥0∞) * ENNReal.ofReal η ^ q := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hN : ((edgesOf z L).card : ℝ) ^ (1 / q) ≤
      ((d : ℝ) * 2 ^ d) ^ (1 / q) * (L : ℝ) ^ ((d : ℝ) / q) := by
    have hL1 : (L : ℝ) + 1 ≤ 2 * L := by
      have : (1 : ℝ) ≤ L := by exact_mod_cast hL
      linarith
    have h1 : ((edgesOf z L).card : ℝ) ≤ (d : ℝ) * 2 ^ d * (L : ℝ) ^ d := by
      calc ((edgesOf z L).card : ℝ) ≤ ((d * (L + 1) ^ d : ℕ) : ℝ) := by
            exact_mod_cast card_edgesOf_le z L
        _ = d * ((L : ℝ) + 1) ^ d := by push_cast; ring
        _ ≤ d * (2 * (L : ℝ)) ^ d := by gcongr
        _ = (d : ℝ) * 2 ^ d * (L : ℝ) ^ d := by rw [mul_pow]; ring
    calc ((edgesOf z L).card : ℝ) ^ (1 / q) ≤ ((d : ℝ) * 2 ^ d * (L : ℝ) ^ d) ^ (1 / q) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) h1 (by positivity)
      _ = ((d : ℝ) * 2 ^ d) ^ (1 / q) * (L : ℝ) ^ ((d : ℝ) / q) := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (L : ℝ) d,
            ← Real.rpow_mul hL0.le]
          congr 2
          ring
  have hbound : ∀ (K : Ω → ℝ) (F : Ω → ℝ≥0∞), Measurable K → (∀ ω, 0 ≤ K ω) →
      ∫⁻ ω, ENNReal.ofReal (K ω) ^ (2 : ℝ) ∂μ ≤ ENNReal.ofReal (d * M) ^ (2 : ℝ) →
      (∀ ω, F ω ≤ ENNReal.ofReal (D ω) * ENNReal.ofReal (K ω)) →
      ∫⁻ ω, F ω ∂μ ≤ ENNReal.ofReal (((edgesOf z L).card : ℝ) ^ (1 / q) * η * (d * M)) := by
    intro K F hK hK0 hK2 hF
    calc ∫⁻ ω, F ω ∂μ ≤ ∫⁻ ω, ENNReal.ofReal (D ω) * ENNReal.ofReal (K ω) ∂μ :=
          lintegral_mono hF
      _ ≤ (∫⁻ ω, ENNReal.ofReal (D ω) ^ q ∂μ) ^ (1 / q) *
          (∫⁻ ω, ENNReal.ofReal (K ω) ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) :=
          lintegral_ofReal_mul_le_rpow_mul_sqrt μ hq hD_meas hK hK0
      _ ≤ (((edgesOf z L).card : ℝ≥0∞) * ENNReal.ofReal η ^ q) ^ (1 / q) *
          (ENNReal.ofReal (d * M) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by gcongr
      _ = ENNReal.ofReal (((edgesOf z L).card : ℝ) ^ (1 / q) * η * (d * M)) := by
          have hdM : 0 ≤ (d : ℝ) * M := by positivity
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            ← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', mul_one_div_cancel two_ne_zero,
            ENNReal.rpow_one, ENNReal.rpow_one, ← ENNReal.ofReal_natCast,
            ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  have hK := measurable_norm_coarse hc' hcm' z L
  have hmom2 := lintegral_norm_coarse_pow_le hc' hcm' hmom (by norm_num : (1 : ℝ) ≤ 2) z hL
  have hpt := fun ω => coarse_sub_norm_le_of_dev (c ω) (c' ω) z L (fun e _ => hc ω e)
    (fun e _ => hc' ω e) (hD0 ω) (fun e he => hdevD ω e he)
  have hA := hbound _ (fun ω => ‖coarseA (c ω) z L (fun e _ => hc ω e) -
      coarseA (c' ω) z L (fun e _ => hc' ω e)‖ₑ) hK.1 (fun ω => norm_nonneg _) hmom2.1
    (fun ω => by
      rw [← ofReal_norm, ← ENNReal.ofReal_mul (hD0 ω)]
      exact ENNReal.ofReal_le_ofReal (hpt ω).1)
  have hB := hbound _ (fun ω => ‖coarseB (c ω) z L (fun e _ => hc ω e) -
      coarseB (c' ω) z L (fun e _ => hc' ω e)‖ₑ) hK.2 (fun ω => norm_nonneg _) hmom2.2
    (fun ω => by
      rw [← ofReal_norm, ← ENNReal.ofReal_mul (hD0 ω)]
      exact ENNReal.ofReal_le_ofReal (hpt ω).2)
  have hT : 0 ≤ ((edgesOf z L).card : ℝ) ^ (1 / q) * η * (d * M) := by positivity
  calc _ ≤ ENNReal.ofReal (((edgesOf z L).card : ℝ) ^ (1 / q) * η * (d * M)) +
        ENNReal.ofReal (((edgesOf z L).card : ℝ) ^ (1 / q) * η * (d * M)) := add_le_add hA hB
    _ = ENNReal.ofReal (((edgesOf z L).card : ℝ) ^ (1 / q) * η * (d * M) +
        ((edgesOf z L).card : ℝ) ^ (1 / q) * η * (d * M)) := (ENNReal.ofReal_add hT hT).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc ((edgesOf z L).card : ℝ) ^ (1 / q) * η * (d * M) +
              ((edgesOf z L).card : ℝ) ^ (1 / q) * η * (d * M)
            = 2 * ((edgesOf z L).card : ℝ) ^ (1 / q) * (η * (d * M)) := by ring
          _ ≤ 2 * (((d : ℝ) * 2 ^ d) ^ (1 / q) * (L : ℝ) ^ ((d : ℝ) / q)) * (η * (d * M)) := by
              gcongr
          _ = _ := by ring

end LatticeHC

end
