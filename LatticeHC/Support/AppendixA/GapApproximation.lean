import LatticeHC.Model
import LatticeHC.Support.AppendixA.AntitoneMeans
import LatticeHC.Support.AppendixA.CoarseComparison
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
import LatticeHC.Support.AppendixA.FluctuationGap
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
# The gap at one scale from the approximation by finite-range fields

Under (H1)–(H2), the gap of the scalar means of `c` at scale `3^n` is at most `C(3^{−κ(n−r_R)} +
3^{nα}R^{−γ})` (proof of `p:coarse`): the positive modification of `c_R` has a finite range
of dependence `MR`, so the finite-range rate bounds its gap, and the coarse-grained matrices of `c`
and `c_R` are compared through the ratio bounds of (H2).
-/

universe u

open MeasureTheory ProbabilityTheory Filter Topology LatticeProb Matrix
open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- The inverse is Lipschitz on `[M⁻¹, ∞)` with constant `M²`. -/
lemma abs_inv_sub_inv_le_of_inv_le {M x y : ℝ} (hM : 0 < M) (hx : M⁻¹ ≤ x) (hy : M⁻¹ ≤ y) :
    |x⁻¹ - y⁻¹| ≤ M ^ 2 * |x - y| := by
  have hx0 : 0 < x := lt_of_lt_of_le (inv_pos.2 hM) hx
  have hy0 : 0 < y := lt_of_lt_of_le (inv_pos.2 hM) hy
  have hxy : 0 < x * y := mul_pos hx0 hy0
  have h1 : x⁻¹ - y⁻¹ = (y - x) / (x * y) := by field_simp
  rw [h1, abs_div, abs_of_pos hxy, abs_sub_comm, div_le_iff₀ hxy]
  have h2 : M⁻¹ * M⁻¹ ≤ x * y := mul_le_mul hx hy (by positivity) hx0.le
  have h3 : 1 ≤ M ^ 2 * (x * y) := by
    calc (1 : ℝ) = M ^ 2 * (M⁻¹ * M⁻¹) := by field_simp
      _ ≤ M ^ 2 * (x * y) := by gcongr
  nlinarith [abs_nonneg (x - y)]

/-- **The scalar means of the coarse-grained matrices of two fields, from the comparison of the
expected norms.** If `E A_□(c) = x Id`, `E B_□(c) = y Id`, `E A_□(c') = x' Id`,
`E B_□(c') = y' Id` on a cube `□` (integrable entries, by moment bounds of order `1`) and
`E‖A_□(c) - A_□(c')‖ + E‖B_□(c) - B_□(c')‖ ≤ K`, then `|x - x'| + |y - y'| ≤ K`
(`abs_sub_le_lintegral_enorm_sub`, entrywise). -/
theorem abs_sub_add_abs_sub_le_of_lintegral_norm_sub_le (hd : 1 ≤ d) {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {M : ℝ} {c c' : Ω → Edge d → ℝ}
    (hc : ∀ ω e, 0 < c ω e) (hc' : ∀ ω e, 0 < c' ω e) (hcm : ∀ e, Measurable fun ω => c ω e)
    (hcm' : ∀ e, Measurable fun ω => c' ω e) (hmom : MomentBound μ c M 1)
    (hmom' : MomentBound μ c' M 1) (z : Site d) {L : ℕ} {x y x' y' K : ℝ}
    (hx : ∀ i j, ∫ ω, coarseA (c ω) z L (fun e _ => hc ω e) i j ∂μ =
      x * (1 : Matrix (Fin d) (Fin d) ℝ) i j)
    (hy : ∀ i j, ∫ ω, coarseB (c ω) z L (fun e _ => hc ω e) i j ∂μ =
      y * (1 : Matrix (Fin d) (Fin d) ℝ) i j)
    (hx' : ∀ i j, ∫ ω, coarseA (c' ω) z L (fun e _ => hc' ω e) i j ∂μ =
      x' * (1 : Matrix (Fin d) (Fin d) ℝ) i j)
    (hy' : ∀ i j, ∫ ω, coarseB (c' ω) z L (fun e _ => hc' ω e) i j ∂μ =
      y' * (1 : Matrix (Fin d) (Fin d) ℝ) i j) (hK0 : 0 ≤ K)
    (hK : ∫⁻ ω, ‖coarseA (c ω) z L (fun e _ => hc ω e) -
        coarseA (c' ω) z L (fun e _ => hc' ω e)‖ₑ ∂μ +
      ∫⁻ ω, ‖coarseB (c ω) z L (fun e _ => hc ω e) -
        coarseB (c' ω) z L (fun e _ => hc' ω e)‖ₑ ∂μ ≤ ENNReal.ofReal K) :
    |x - x'| + |y - y'| ≤ K := by
  have h1 := abs_sub_le_lintegral_enorm_sub hd
    (fun ω => coarseA (c ω) z L (fun e _ => hc ω e))
    (fun ω => coarseA (c' ω) z L (fun e _ => hc' ω e))
    (fun i j => (integrable_coarse_entry hc hcm hmom z i j).1)
    (fun i j => (integrable_coarse_entry hc' hcm' hmom' z i j).1) hx hx'
  have h2 := abs_sub_le_lintegral_enorm_sub hd
    (fun ω => coarseB (c ω) z L (fun e _ => hc ω e))
    (fun ω => coarseB (c' ω) z L (fun e _ => hc' ω e))
    (fun i j => (integrable_coarse_entry hc hcm hmom z i j).2)
    (fun i j => (integrable_coarse_entry hc' hcm' hmom' z i j).2) hy hy'
  have h3 := (add_le_add h1 h2).trans hK
  rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),
    ENNReal.ofReal_le_ofReal_iff hK0] at h3
  exact h3

/-- **The gap at one scale, from the approximation by a finite-range field.** The constants
`κ, C₀` are those of `finite_range_rate` (`hFR`). For `M ≥ 2` there is `C ≥ 0`, independent of the
probability space, such that, under (H1), (H2), for the scalar means `a, b` of `c` (`CubeMeans`),
every `n` and every integer `R ≥ 2` with `r_R = ⌈log₃(C₀(MR+1))⌉ ≤ n`:
`a(3^n) - b(3^n)⁻¹ ≤ C (3^{-κ(n - r_R)} + 3^{nα} R^{-γ})`, `α = d/P_γ`, `P_γ = ratioExp d γ`.
Route (proof of `p:coarse`, without the choice `R = 3^{⌈tn⌉}`): let `c̃` be the
positive modification of `cR R` (`exists_pos_modification` with
`momentBound_of_hypH1_cR`, `ae_pos_of_momentBound`); it is an `IsFiniteRangeLaw d M (M R)`
(`isFiniteRangeLaw_cR`, `isFiniteRangeLaw_of_ae_eq`), so `hFR` (with `R ↦ M R`) gives
scalar means `a^R, b^R ∈ [M⁻¹, M]` of `c̃` with `a^R_n - (b^R_n)⁻¹ ≤ C_FR 3^{-κ(n - r_R)}`. By
`coarse_comparison` (`q = P_γ ≥ 64 ≥ 2`, `η = M R^{-γ}`; the ratios of (H2) are those of `c̃`
almost surely, `eLpNorm_congr_ae`; `MomentBound μ c̃ M 2` by `momentBound_of_isFiniteRangeLaw`)
and `abs_sub_le_lintegral_enorm_sub` (integrable entries by `integrable_coarse_entry`),
`|a_n - a^R_n| + |b_n - b^R_n| ≤ C_G (3^n)^{d/q} M R^{-γ}`; and
`|b_n⁻¹ - (b^R_n)⁻¹| ≤ M² |b_n - b^R_n|` on `[M⁻¹, M]`. -/
theorem gap_bound_of_approximation (hd : 3 ≤ d) (γ : ℝ) (hFR : FiniteRangeRateConcl.{u} d) :
    ∃ κ C₀ : ℝ, 0 < κ ∧ κ < 1 ∧ ∀ M : ℝ, 2 ≤ M → ∃ C : ℝ, 0 ≤ C ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (c : Ω → Edge d → ℝ) (hc : ∀ ω e, 0 < c ω e) (m : Ω → Site d → ℝ)
        (cR : ℕ → Ω → Edge d → ℝ), (∀ e, Measurable fun ω => c ω e) →
        (∀ R e, Measurable fun ω => cR R ω e) → HypH1 d M μ c m cR → HypH2 d γ M μ c cR →
      ∀ a b : ℕ → ℝ, CubeMeans μ c hc a b →
      (∀ L : ℕ, 1 ≤ L → M⁻¹ ≤ a L ∧ a L ≤ M ∧ M⁻¹ ≤ b L ∧ b L ≤ M ∧ 1 ≤ a L * b L) →
      ∀ n R : ℕ, 2 ≤ R → ⌈Real.logb 3 (C₀ * (M * R + 1))⌉ ≤ (n : ℤ) →
        a (3 ^ n) - (b (3 ^ n))⁻¹ ≤ C * ((3 : ℝ) ^
            (-(κ * ((n : ℝ) - ⌈Real.logb 3 (C₀ * (M * R + 1))⌉))) +
          (3 : ℝ) ^ ((n : ℝ) * ((d : ℝ) / ratioExp d γ)) * (R : ℝ) ^ (-γ)) := by
  obtain ⟨κ, C₀, hκ0, hκ1, hC⟩ := hFR
  refine ⟨κ, C₀, hκ0, hκ1, fun M hM => ?_⟩
  obtain ⟨CFR, hCFR⟩ := hC M hM
  have hq : 2 ≤ ratioExp d γ := le_trans (by norm_num) (le_max_left _ _)
  obtain ⟨CG, hCG0, hCG⟩ := coarse_comparison.{u} (d := d) (by omega) M (by linarith)
    (ratioExp d γ) hq
  have hM0 : 0 < M := by linarith
  refine ⟨|CFR| + M ^ 3 * CG, by positivity, ?_⟩
  intro Ω _ μ _ c hc m cR hcm hcRm hH1 hH2 a b hab hbd n R hR hn
  have hP : 2 ≤ momentExp d := le_trans (by norm_num) (le_momentExp d)
  -- the positive modification of `cR R`, a finite-range law
  have hmomR : MomentBound μ (cR R) M 2 :=
    momentBound_of_hypH1_cR hR (hcRm R) hH1 (by norm_num) hP
  obtain ⟨c', hc', hcm', hae⟩ := exists_pos_modification (hcRm R) (by norm_num) hmomR
  have hlaw : IsFiniteRangeLaw d M (M * R) μ c' :=
    isFiniteRangeLaw_of_ae_eq hae (isFiniteRangeLaw_cR hH1 hH2 hR)
  have hmom1 : MomentBound μ c M 1 := momentBound_of_hypH1_c hcm hH1 (by norm_num) (by linarith)
  have hmom1' : MomentBound μ c' M 1 :=
    momentBound_of_isFiniteRangeLaw hcm' hlaw (by norm_num) (by linarith)
  have hmom2' : MomentBound μ c' M 2 := momentBound_of_isFiniteRangeLaw hcm' hlaw (by norm_num) hP
  -- the decay for the finite-range field
  obtain ⟨a', b', hprop, -, -, hrate⟩ := hCFR (M * R) (by positivity) μ c' hc' hcm' hlaw
  have hdecay := hrate n hn
  -- comparison of the means
  have hη : 0 ≤ M * (R : ℝ) ^ (-γ) := by positivity
  have hratio : ∀ e, eLpNorm (fun ω => c ω e / c' ω e - 1) (ENNReal.ofReal (ratioExp d γ)) μ +
      eLpNorm (fun ω => c' ω e / c ω e - 1) (ENNReal.ofReal (ratioExp d γ)) μ ≤
        ENNReal.ofReal (M * (R : ℝ) ^ (-γ)) := fun e => by
    have h1 : eLpNorm (fun ω => c ω e / c' ω e - 1) (ENNReal.ofReal (ratioExp d γ)) μ =
        eLpNorm (fun ω => c ω e / cR R ω e - 1) (ENNReal.ofReal (ratioExp d γ)) μ :=
      eLpNorm_congr_ae (hae.mono fun ω hω => by simp only [hω])
    have h2 : eLpNorm (fun ω => c' ω e / c ω e - 1) (ENNReal.ofReal (ratioExp d γ)) μ =
        eLpNorm (fun ω => cR R ω e / c ω e - 1) (ENNReal.ofReal (ratioExp d γ)) μ :=
      eLpNorm_congr_ae (hae.mono fun ω hω => by simp only [hω])
    rw [h1, h2]
    exact (hH2 R hR).2 e
  have hL : 1 ≤ 3 ^ n := Nat.one_le_pow _ _ (by norm_num)
  have hcmp := hCG μ c c' hc hc' hcm hcm' hmom2' _ hη hratio 0 (3 ^ n) hL
  have hsum := abs_sub_add_abs_sub_le_of_lintegral_norm_sub_le (by omega) hc hc' hcm hcm' hmom1
    hmom1' 0 (x := a (3 ^ n)) (y := b (3 ^ n)) (x' := a' n) (y' := b' n)
    (fun i j => (hab 0 (3 ^ n) hL i j).1) (fun i j => (hab 0 (3 ^ n) hL i j).2)
    (fun i j => (hprop n).2.2.2.2.1 i j) (fun i j => (hprop n).2.2.2.2.2.1 i j)
    (by positivity) hcmp
  have hLpow : ((3 ^ n : ℕ) : ℝ) ^ ((d : ℝ) / ratioExp d γ) =
      (3 : ℝ) ^ ((n : ℝ) * ((d : ℝ) / ratioExp d γ)) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  rw [hLpow] at hsum
  -- the one-sided bound from the triangle inequality
  have hb1 := hbd (3 ^ n) hL
  have hb2 := hprop n
  have hinv := abs_inv_sub_inv_le_of_inv_le hM0 hb2.2.2.1 hb1.2.2.1
  have hM2 : 1 ≤ M ^ 2 := by nlinarith
  set X : ℝ := (3 : ℝ) ^ (-(κ * ((n : ℝ) - ⌈Real.logb 3 (C₀ * (M * R + 1))⌉))) with hX
  set T : ℝ := (3 : ℝ) ^ ((n : ℝ) * ((d : ℝ) / ratioExp d γ)) with hT
  set ρ : ℝ := (R : ℝ) ^ (-γ) with hρ
  have hX0 : 0 ≤ X := by positivity
  have hT0 : 0 ≤ T := by positivity
  have hρ0 : 0 ≤ ρ := by positivity
  have hda := abs_nonneg (a (3 ^ n) - a' n)
  have hdb := abs_nonneg (b (3 ^ n) - b' n)
  have e1 : a (3 ^ n) - (b (3 ^ n))⁻¹ ≤
      |a (3 ^ n) - a' n| + CFR * X + M ^ 2 * |b (3 ^ n) - b' n| := by
    have h1 := le_abs_self (a (3 ^ n) - a' n)
    have h2 := le_abs_self ((b' n)⁻¹ - (b (3 ^ n))⁻¹)
    have h3 : |b' n - b (3 ^ n)| = |b (3 ^ n) - b' n| := abs_sub_comm _ _
    rw [h3] at hinv
    linarith
  have e2 : |a (3 ^ n) - a' n| ≤ M ^ 2 * |a (3 ^ n) - a' n| :=
    le_mul_of_one_le_left hda hM2
  have e3 : M ^ 2 * (|a (3 ^ n) - a' n| + |b (3 ^ n) - b' n|) ≤
      M ^ 2 * (CG * T * (M * ρ)) := mul_le_mul_of_nonneg_left hsum (by positivity)
  have e4 : CFR * X ≤ |CFR| * X := mul_le_mul_of_nonneg_right (le_abs_self _) hX0
  have e5 : M ^ 2 * (CG * T * (M * ρ)) = M ^ 3 * CG * (T * ρ) := by ring
  have e6 : M ^ 3 * CG * (T * ρ) ≤ M ^ 3 * CG * (X + T * ρ) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have e7 : |CFR| * X ≤ |CFR| * (X + T * ρ) :=
    mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hT0 hρ0]) (abs_nonneg _)
  calc a (3 ^ n) - (b (3 ^ n))⁻¹
      ≤ |a (3 ^ n) - a' n| + CFR * X + M ^ 2 * |b (3 ^ n) - b' n| := e1
    _ ≤ M ^ 2 * (|a (3 ^ n) - a' n| + |b (3 ^ n) - b' n|) + CFR * X := by nlinarith
    _ ≤ (|CFR| + M ^ 3 * CG) * (X + T * ρ) := by nlinarith

end LatticeHC

end
