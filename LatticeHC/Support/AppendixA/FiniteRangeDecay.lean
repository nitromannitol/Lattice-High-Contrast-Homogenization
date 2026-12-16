import LatticeHC.Model
import LatticeHC.Support.AppendixA.AntitoneMeans
import LatticeHC.Support.AppendixA.BlockAverageVariance
import LatticeHC.Support.AppendixA.CoarseComparison
import LatticeHC.Support.AppendixA.CoarseDefs
import LatticeHC.Support.AppendixA.CoarseDuality
import LatticeHC.Support.AppendixA.CoarseEntryIntegrable
import LatticeHC.Support.AppendixA.CoarseFirstRecursion
import LatticeHC.Support.AppendixA.CoarseFrozenForm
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
import LatticeHC.Support.AppendixA.EffectiveConductivityProvider
import LatticeHC.Support.AppendixA.EffectivePositive
import LatticeHC.Support.AppendixA.EffectiveUpper
import LatticeHC.Support.AppendixA.ExpectedCubeForms
import LatticeHC.Support.AppendixA.FaceWeight
import LatticeHC.Support.AppendixA.FiniteRangeFrozenForm
import LatticeHC.Support.AppendixA.FiniteRangeTransfer
import LatticeHC.Support.AppendixA.FluctuationGap
import LatticeHC.Support.AppendixA.GapApproximation
import LatticeHC.Support.AppendixA.HarmonicCoordinate
import LatticeHC.Support.AppendixA.HypMoments
import LatticeHC.Support.AppendixA.MeanProduct
import LatticeHC.Support.AppendixA.MeanTiles
import LatticeHC.Support.AppendixA.PartitionAverageA
import LatticeHC.Support.AppendixA.PartitionAverageB
import LatticeHC.Support.AppendixA.Sandwich
import LatticeHC.Support.AppendixA.ScalarMeans
import LatticeHC.Support.AppendixA.UniverseReduction
import LatticeHC.Support.AppendixA.VarianceFluct
import LatticeHC.Support.AppendixA.VarianceGap

/-!
# The decay of the gap under a finite range of dependence

Steps 2–5 of the proof of `p:finite-range` (ii), for probability spaces
in `Type`: the weak-norm input and the variance bounds give a first recursion, whose pigeonhole
yields a scale `n₀` with a small gap; after normalizing the conductances there, the second recursion
contracts the gap geometrically, and undoing the normalization gives `δ_n ≤ C 3^{−κ(n−r_R)}`.
-/

universe u

open MeasureTheory ProbabilityTheory Filter Topology LatticeProb Matrix
open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- Replacing `C₀` by `max |C₀| 1` does not decrease the entry scale: for `R ≥ 0`,
`log₃ (C₀ (R + 1)) ≤ log₃ (max |C₀| 1 * (R + 1))` (`log 0 = 0` and `log x = log |x|` are the
junk values, and `max |C₀| 1 * (R + 1) ≥ 1`). -/
theorem logb_three_le_of_abs_le {C₀W : ℝ} {R : ℝ} (hR : 0 ≤ R) :
    Real.logb 3 (C₀W * (R + 1)) ≤ Real.logb 3 (max |C₀W| 1 * (R + 1)) := by
  have hR1 : 0 < R + 1 := by linarith
  have hge : 1 ≤ max |C₀W| 1 * (R + 1) := by
    nlinarith [le_max_right |C₀W| 1, le_max_left |C₀W| 1, abs_nonneg C₀W]
  by_cases h0 : C₀W = 0
  · have : C₀W * (R + 1) = 0 := by rw [h0, zero_mul]
    rw [this, Real.logb_zero]
    exact Real.logb_nonneg (by norm_num) hge
  · rw [Real.logb, Real.logb, div_le_div_iff_of_pos_right (Real.log_pos (by norm_num)),
      ← Real.log_abs, abs_mul, abs_of_pos hR1]
    exact Real.log_le_log (mul_pos (abs_pos.2 h0) hR1)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hR1.le)

/-- The entry scale `r = ⌈log₃ (C (R + 1))⌉₊` satisfies `3 ^ r > R` for `C ≥ 1`, `R ≥ 0`. -/
theorem lt_three_pow_ceil_logb {C R : ℝ} (hC : 1 ≤ C) (hR : 0 ≤ R) :
    R < (3 : ℝ) ^ ⌈Real.logb 3 (C * (R + 1))⌉₊ := by
  have hpos : 0 < C * (R + 1) := by nlinarith
  have h1 : Real.logb 3 (C * (R + 1)) ≤ ⌈Real.logb 3 (C * (R + 1))⌉₊ := Nat.le_ceil _
  have h2 : C * (R + 1) ≤ (3 : ℝ) ^ ((⌈Real.logb 3 (C * (R + 1))⌉₊ : ℕ) : ℝ) := by
    calc C * (R + 1) = (3 : ℝ) ^ (Real.logb 3 (C * (R + 1))) :=
          (Real.rpow_logb (by norm_num) (by norm_num) hpos).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
  rw [Real.rpow_natCast] at h2
  nlinarith

/-- The scalar means of the triadic matrices of the rescaled conductances `c' = t c` are `t a_n`
and `t⁻¹ b_n` (integral linearity). -/
theorem triadic_means_of_eq_smul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c c' : Ω → Edge d → ℝ} (hc : ∀ ω e, 0 < c ω e) (hc' : ∀ ω e, 0 < c' ω e) {t : ℝ}
    (ht : 0 < t) (hct : ∀ ω e, c' ω e = t * c ω e) {a b : ℕ → ℝ}
    (hab : ∀ n i j, ∫ ω, triadicA c hc n ω i j ∂μ = a n * (1 : Matrix (Fin d) (Fin d) ℝ) i j ∧
      ∫ ω, triadicB c hc n ω i j ∂μ = b n * (1 : Matrix (Fin d) (Fin d) ℝ) i j) :
    ∀ n i j, ∫ ω, triadicA c' hc' n ω i j ∂μ =
        (t * a n) * (1 : Matrix (Fin d) (Fin d) ℝ) i j ∧
      ∫ ω, triadicB c' hc' n ω i j ∂μ =
        (t⁻¹ * b n) * (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
  intro n i j
  have hA := triadicA_smul hc hc' ht hct n
  have hB := triadicB_smul hc hc' ht hct n
  simp only [hA, hB, Matrix.smul_apply, smul_eq_mul, integral_const_mul, (hab n i j).1,
    (hab n i j).2]
  exact ⟨by ring, by ring⟩

/-- The normalization factor `t = (a / b)^{-1/2}` of the normalized conductances lies in
`[M⁻¹, M]` when `a, b ∈ [M⁻¹, M]`. -/
theorem normalization_factor_bounds {M a b : ℝ} (hM : 1 ≤ M) (ha : M⁻¹ ≤ a ∧ a ≤ M)
    (hb : M⁻¹ ≤ b ∧ b ≤ M) :
    0 < (Real.sqrt (a / b))⁻¹ ∧ M⁻¹ ≤ (Real.sqrt (a / b))⁻¹ ∧
      (Real.sqrt (a / b))⁻¹ ≤ M := by
  have hM0 : 0 < M := by linarith
  have hMi : 0 < M⁻¹ := inv_pos.2 hM0
  have ha0 : 0 < a := lt_of_lt_of_le hMi ha.1
  have hb0 : 0 < b := lt_of_lt_of_le hMi hb.1
  have hab : 0 < a / b := div_pos ha0 hb0
  have hs0 : 0 < Real.sqrt (a / b) := Real.sqrt_pos.2 hab
  have hlow : M⁻¹ ≤ Real.sqrt (a / b) := by
    rw [Real.le_sqrt' hMi, le_div_iff₀ hb0]
    have h1 : M⁻¹ ^ 2 * b ≤ M⁻¹ ^ 2 * M := mul_le_mul_of_nonneg_left hb.2 (by positivity)
    have h2 : M⁻¹ ^ 2 * M = M⁻¹ := by field_simp
    calc M⁻¹ ^ 2 * b ≤ M⁻¹ ^ 2 * M := h1
      _ = M⁻¹ := h2
      _ ≤ a := ha.1
  have hup : Real.sqrt (a / b) ≤ M := by
    rw [Real.sqrt_le_left hM0.le, div_le_iff₀ hb0]
    have h1 : M ^ 2 * b ≥ M ^ 2 * M⁻¹ := mul_le_mul_of_nonneg_left hb.1 (by positivity)
    have h2 : M ^ 2 * M⁻¹ = M := by field_simp
    linarith [ha.2]
  refine ⟨inv_pos.2 hs0, ?_, ?_⟩
  · exact inv_anti₀ hs0 hup
  · rw [inv_le_comm₀ hs0 hM0]
    exact hlow

/-- Bookkeeping of the entry scale: a gap `δ` bounded by `M` everywhere and by
`M C₁ ϱ^{n - n₁}` from the scale `n₁ ≤ r + S` on is at most `M max(1, C₁) ϱ^{-S} ϱ^{n - r}` for
`n ≥ r` (`0 < ϱ < 1`). -/
theorem gap_decay_of_entry {ϱ M C₁ : ℝ} {r S n₁ : ℕ} (hϱ0 : 0 < ϱ) (hϱ1 : ϱ < 1) (hM : 0 ≤ M)
    (hn₁ : n₁ ≤ r + S) {δ : ℕ → ℝ} (hδM : ∀ n, δ n ≤ M)
    (hδ : ∀ n, n₁ ≤ n → δ n ≤ M * C₁ * ϱ ^ (n - n₁)) {n : ℕ} (hn : r ≤ n) :
    δ n ≤ M * max 1 C₁ * (ϱ ^ S)⁻¹ * ϱ ^ (n - r) := by
  have hS : 0 < ϱ ^ S := pow_pos hϱ0 S
  have hm : 0 ≤ M * max 1 C₁ := mul_nonneg hM (le_trans zero_le_one (le_max_left _ _))
  have key : M * max 1 C₁ * (ϱ ^ S)⁻¹ * ϱ ^ (n - r) =
      M * max 1 C₁ * ((ϱ ^ S)⁻¹ * ϱ ^ (n - r)) := by ring
  rw [key]
  by_cases hnn : n₁ ≤ n
  · have h1 : ϱ ^ (n - n₁) ≤ (ϱ ^ S)⁻¹ * ϱ ^ (n - r) := by
      rw [← div_eq_inv_mul, le_div_iff₀ hS, ← pow_add]
      exact pow_le_pow_of_le_one hϱ0.le hϱ1.le (by omega)
    calc δ n ≤ M * C₁ * ϱ ^ (n - n₁) := hδ n hnn
      _ ≤ M * max 1 C₁ * ϱ ^ (n - n₁) := by
          gcongr
          exact le_max_right _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 hm
  · have h1 : 1 ≤ (ϱ ^ S)⁻¹ * ϱ ^ (n - r) := by
      rw [← div_eq_inv_mul, one_le_div hS]
      exact pow_le_pow_of_le_one hϱ0.le hϱ1.le (by omega)
    calc δ n ≤ M := hδM n
      _ ≤ M * max 1 C₁ := le_mul_of_one_le_right hM (le_max_left _ _)
      _ = M * max 1 C₁ * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 hm

/-- The geometric rate `ϱ` dominates the triadic rate `3 ^ (-κ)` for any `κ ≤ -log₃ ϱ`:
`ϱ ^ (n - r) ≤ 3 ^ (-(κ (n - r)))` for `r ≤ n`. -/
theorem pow_sub_le_three_rpow_neg {ϱ κ : ℝ} (hϱ0 : 0 < ϱ) (hκ : κ ≤ -Real.logb 3 ϱ) {r n : ℕ}
    (hrn : r ≤ n) : ϱ ^ (n - r) ≤ (3 : ℝ) ^ (-(κ * ((n : ℝ) - r))) := by
  have h1 : ϱ = (3 : ℝ) ^ (Real.logb 3 ϱ) :=
    (Real.rpow_logb (by norm_num) (by norm_num) hϱ0).symm
  have h2 : ϱ ^ (n - r) = (3 : ℝ) ^ (Real.logb 3 ϱ * ((n - r : ℕ) : ℝ)) := by
    rw [Real.rpow_mul_natCast (by norm_num), ← h1]
  rw [h2]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  rw [Nat.cast_sub hrn]
  have : (0 : ℝ) ≤ (n : ℝ) - r := sub_nonneg.2 (by exact_mod_cast hrn)
  nlinarith

/-- The fluctuation bound of the original conductances gives the one of the normalized
conductances `c' = t c`, `t ∈ [M⁻¹, M]`, with the constant `M⁴ K`: `v' ≤ M² v` and
`x = δ_ℓ ≤ M δ'_ℓ`. -/
theorem normalized_fluct_bound {M t K x y w : ℝ} {v v' : ℝ≥0∞} (hM : 1 ≤ M) (htM : M⁻¹ ≤ t)
    (hK : 0 ≤ K) (hw : 0 ≤ w) (hx : 0 ≤ x) (hxy : y = t * x)
    (hv' : v' ≤ ENNReal.ofReal (M ^ 2) * v) (hv : v ≤ ENNReal.ofReal (K * (x ^ 2 + w))) :
    v' ≤ ENNReal.ofReal (M ^ 4 * K * (y ^ 2 + w)) := by
  have hM0 : 0 < M := by linarith
  have hM2 : 1 ≤ M ^ 2 := one_le_pow₀ hM
  have hxM : x ≤ M * y := by
    have h1 : M⁻¹ * x ≤ t * x := mul_le_mul_of_nonneg_right htM hx
    rw [← hxy] at h1
    calc x = M * (M⁻¹ * x) := by field_simp
      _ ≤ M * y := mul_le_mul_of_nonneg_left h1 hM0.le
  have hx2 : x ^ 2 ≤ M ^ 2 * y ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hx hxM 2
  refine hv'.trans ((mul_le_mul_right hv _).trans ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hy2 : 0 ≤ y ^ 2 := sq_nonneg y
  have hKw : 0 ≤ K * w := mul_nonneg hK hw
  have h1 : M ^ 2 * (K * (x ^ 2 + w)) ≤ M ^ 2 * (K * (M ^ 2 * y ^ 2 + w)) := by
    gcongr
  have h2 : M ^ 2 * (K * (M ^ 2 * y ^ 2 + w)) ≤ M ^ 4 * K * (y ^ 2 + w) := by
    have : M ^ 2 * (K * (M ^ 2 * y ^ 2 + w)) = M ^ 4 * K * y ^ 2 + M ^ 2 * (K * w) := by ring
    rw [this]
    have h3 : M ^ 2 * (K * w) ≤ M ^ 4 * (K * w) := by
      have : M ^ 4 = M ^ 2 * M ^ 2 := by ring
      rw [this, mul_assoc]
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hKw hM2) (by positivity)
    nlinarith
  exact h1.trans h2

/-- **The decay of `δ_n = a_n - b_n⁻¹` from the weak-norm input**, for `Ω : Type`. This is the
assembly of Steps 2–5 of the proof of `p:finite-range (ii)` from `hWeak` and the sub-lemmas.
Constants: `κ₀, ε₀, C₀^W, C₁^W, C₂^W` from `hWeak`; `C₀ := max |C₀^W| 1` (so that `3^r > R`
for `r = ⌈log₃(C₀(R+1))⌉` and `r₀ ≤ r`, `r₀ = ⌈log₃(C₀^W(R+1))⌉₊`, since `log |x| = log x`);
`C₂ := max C₂^W 1`; `ϱ` from `geometric_decay_of_recursion` with `(κ₀, C₂, θ = d)` and
`κ := min(-log₃ ϱ, 1/2)`.
For `M ≥ 2`: `K` from `variance_bounds`; `V` from `coarseDeviation_le`; `K₁` from
`recursion_of_weak_one`; `N` from `exists_scale_small_gap` with `ε = min(ε₀, ε₁)/M`, where
`(ε₁, C₁')` come from `geometric_decay_of_recursion` with `K' = M⁴K`.
Given the data, with `δ_n = a_n - b_n⁻¹` (antitone by the decrease of `a`, `b`):
(1) `hWeak`'s first conclusion and `variance_bounds` give the recursion hypothesis of
`exists_scale_small_gap` for `n ≥ r + 2j` (`recursion_of_weak_one`);
(2) `exists_scale_small_gap` yields `n₀ ∈ [r, r + N]` with `δ_{n₀} ≤ ε/M`;
(3) normalize `c' = c/√(a_{n₀}/b_{n₀})`, `t = (a_{n₀}/b_{n₀})^{-1/2} ∈ [M⁻¹, M]`, with means
`a' = t a`, `b' = t⁻¹ b`, `δ' = tδ ≤ ε` and `v'_k ≤ M² v_k` (`normalized_means_deviation`);
apply `hWeak`'s second conclusion at `n₁ = n₀ + ⌈C₁^W log(2+M)⌉₊`, plug in the second bound of
`variance_bounds` (`δ_ℓ ≤ Mδ'_ℓ`) and get the recursion hypothesis of
`geometric_decay_of_recursion` (`recursion_of_weak_two`); `geometric_decay_of_recursion` gives
`δ'_{n₁+j} ≤ C₁'ϱ^j`;
(4) `δ_n = δ'_n/t ≤ M C₁' ϱ^{n-n₁}` for `n ≥ n₁`, `δ_n ≤ M` otherwise, and `n₁ ≤ r + N + ⌈C₁^W
log(2+M)⌉₊`: this gives `δ_n ≤ C 3^{-κ(n - r)}` for `n ≥ r` (`ϱ^{n-r}` decreases in `ϱ`, so the
smaller `κ ≤ -log₃ ϱ` is harmless; the `ℤ`-ceiling of the statement equals the `ℕ`-ceiling since
`C₀(R+1) ≥ 1`). -/
theorem finite_range_decay_type0 (hd : 2 ≤ d) (hWeak : WeakNormAt d) : DecayConcl.{0} d := by
  obtain ⟨κ₀, ε₀, C₀W, C₁W, C₂W, hκ₀, hκ₀1, hε₀, hε₀1, hW⟩ := hWeak
  have hd1 : 1 ≤ d := by omega
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd1' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  obtain ⟨ϱ, hϱ0, hϱ1, hE2⟩ := geometric_decay_of_recursion κ₀ (max C₂W 1) (d : ℝ) hκ₀
    (le_max_right _ _) hdpos
  have hlogϱ : 0 < -Real.logb 3 ϱ := neg_pos.2 (Real.logb_neg (by norm_num) hϱ0 hϱ1)
  refine ⟨min (-Real.logb 3 ϱ) (1 / 2), max |C₀W| 1, lt_min hlogϱ (by norm_num),
    lt_of_le_of_lt (min_le_right _ _) (by norm_num), fun M hM => ?_⟩
  have hM1 : (1 : ℝ) ≤ M := by linarith
  have hM0 : (0 : ℝ) < M := by linarith
  obtain ⟨Ka, hKa0, hKa⟩ := variance_bound_var.{0} hd1 M hM1
  obtain ⟨Kb, hKb0, hKb⟩ := variance_bound_fluct.{0} hd1 M hM1
  obtain ⟨ε₁, C₁', hε₁, hC₁', hE2K⟩ := hE2 (M ^ 4 * Kb) (by positivity)
  obtain ⟨CW, hCW⟩ := hW M hM
  obtain ⟨K₁, hK₁, hrec⟩ := recursion_of_weak_one (κ₀ := κ₀) (θ := (d : ℝ)) (C := CW)
    (K := Ka) (V := 2 * (2 * (d * M) ^ 2 + 2 * M ^ 2)) (M := M) hκ₀ (hκ₀1.trans hd1') hM0 hKa0
    (by positivity)
  obtain ⟨N, hN⟩ := exists_scale_small_gap κ₀ M K₁ (min ε₀ ε₁ / M) hκ₀ hK₁
    (by have := lt_min hε₀ hε₁; positivity)
  refine ⟨M * max 1 C₁' * (ϱ ^ (N + ⌈C₁W * Real.log (2 + M)⌉₊))⁻¹, fun R hR Ω _ μ _ c hc hcm hlaw
    a b hab hbd hanta hantb n hn => ?_⟩
  have hR1 : 1 ≤ max |C₀W| 1 * (R + 1) := by
    nlinarith [le_max_right |C₀W| 1, le_max_left |C₀W| 1, abs_nonneg C₀W]
  have hceil : ⌈Real.logb 3 (max |C₀W| 1 * (R + 1))⌉ =
      ((⌈Real.logb 3 (max |C₀W| 1 * (R + 1))⌉₊ : ℕ) : ℤ) :=
    (Int.natCast_ceil_eq_ceil (Real.logb_nonneg (by norm_num) hR1)).symm
  have hr₀r : ⌈Real.logb 3 (C₀W * (R + 1))⌉₊ ≤ ⌈Real.logb 3 (max |C₀W| 1 * (R + 1))⌉₊ :=
    Nat.ceil_mono (logb_three_le_of_abs_le hR)
  have hRr : R < (3 : ℝ) ^ ⌈Real.logb 3 (max |C₀W| 1 * (R + 1))⌉₊ :=
    lt_three_pow_ceil_logb (le_max_right _ _) hR
  generalize ⌈Real.logb 3 (max |C₀W| 1 * (R + 1))⌉₊ = r at hceil hr₀r hRr
  generalize hr₀ : ⌈Real.logb 3 (C₀W * (R + 1))⌉₊ = r₀ at hr₀r
  rw [hceil] at hn ⊢
  have hrn : r ≤ n := by exact_mod_cast hn
  simp only [Int.cast_natCast]
  obtain ⟨hw1, hw2⟩ := hCW R hR μ c hc hcm hlaw a b hab
  rw [hr₀] at hw1 hw2
  have hapos : ∀ k, 0 < a k := fun k => lt_of_lt_of_le (inv_pos.2 hM0) (hbd k).1
  have hbpos : ∀ k, 0 < b k := fun k => lt_of_lt_of_le (inv_pos.2 hM0) (hbd k).2.2.1
  have hδanti : Antitone (fun k => a k - (b k)⁻¹) := fun k l hkl =>
    sub_le_sub (hanta hkl) (inv_anti₀ (hbpos l) (hantb hkl))
  have hδ0 : ∀ k, 0 ≤ a k - (b k)⁻¹ := fun k => sub_nonneg.2 (hbd k).2.2.2.2
  have hδM : ∀ k, a k - (b k)⁻¹ ≤ M := fun k => by
    have := inv_pos.2 (hbpos k)
    linarith [(hbd k).2.1]
  have hmom : MomentBound μ c M 2 := by
    exact momentBound_of_isFiniteRangeLaw hcm hlaw (by norm_num)
      (le_trans (by norm_num) (le_momentExp d))
  have hvV : ∀ k, coarseDeviation μ c hc a b k ≤
      ENNReal.ofReal (2 * (2 * (d * M) ^ 2 + 2 * M ^ 2)) := fun k =>
    coarseDeviation_le hc hcm hmom (fun n => by rw [abs_of_pos (hapos n)]; exact (hbd n).2.1)
      (fun n => by rw [abs_of_pos (hbpos n)]; exact (hbd n).2.2.2.1) k
  have hRℓ : ∀ ℓ, r ≤ ℓ → R < (3 : ℝ) ^ ℓ := fun ℓ hℓ =>
    lt_of_lt_of_le hRr (pow_le_pow_right₀ (by norm_num) hℓ)
  -- Step 2: the entry scale
  have hrec1 := hrec r₀ r hr₀r (fun k => a k - (b k)⁻¹)
    (fun k => coarseDeviation μ c hc a b k) hδanti hδ0 hδM hvV
    (fun ℓ k hrℓ hℓk => hKa hR μ c hc hcm hlaw a b hab hbd hanta hantb ℓ k hℓk (hRℓ ℓ hrℓ)) hw1
  obtain ⟨n₀, hn₀r, hn₀N, hn₀δ⟩ := hN r (fun k => a k - (b k)⁻¹) hδanti hδ0 hδM hrec1
  have hn₀r₀ : r₀ ≤ n₀ := hr₀r.trans hn₀r
  -- Step 3: the normalized conductances
  obtain ⟨ht0, htl, htu⟩ := normalization_factor_bounds hM1 ⟨(hbd n₀).1, (hbd n₀).2.1⟩
    ⟨(hbd n₀).2.2.1, (hbd n₀).2.2.2.1⟩
  set s : ℝ := Real.sqrt (a n₀ / b n₀) with hs
  set t : ℝ := s⁻¹ with ht
  set c' : Ω → Edge d → ℝ := fun ω e => c ω e / s with hc'def
  have hcct : ∀ ω e, c' ω e = t * c ω e := fun ω e => by
    simp only [hc'def]
    rw [ht, div_eq_inv_mul]
  have hc'pos : ∀ ω e, 0 < c' ω e := fun ω e => by
    rw [hcct]
    exact mul_pos ht0 (hc ω e)
  have hab' := triadic_means_of_eq_smul hc hc'pos ht0 hcct hab
  have hN1 := normalized_means_deviation hd1 hc hc'pos ht0 hcct hab hab'
  have hδn₀ : a n₀ - (b n₀)⁻¹ ≤ min ε₀ ε₁ / M := hn₀δ
  have hweak2 := hw2 (min ε₀ ε₁) (lt_min hε₀ hε₁) (min_le_left _ _) n₀ hn₀r₀ hδn₀ c' hc'pos
    (fun ω e => rfl) (fun n => t * a n) (fun n => t⁻¹ * b n) hab'
  have hδ'eq : ∀ k, t * a k - (t⁻¹ * b k)⁻¹ = t * (a k - (b k)⁻¹) := fun k => by
    rw [mul_inv, inv_inv]
    ring
  have hδ'anti : Antitone (fun k => t * a k - (t⁻¹ * b k)⁻¹) := fun k l hkl => by
    simp only [hδ'eq]
    exact mul_le_mul_of_nonneg_left (hδanti hkl) ht0.le
  have hδ'0 : ∀ k, 0 ≤ t * a k - (t⁻¹ * b k)⁻¹ := fun k => by
    rw [hδ'eq]
    exact mul_nonneg ht0.le (hδ0 k)
  have hmaxM : max t t⁻¹ ^ 2 ≤ M ^ 2 :=
    pow_le_pow_left₀ (le_max_of_le_left ht0.le) (max_le htu ((inv_le_comm₀ ht0 hM0).2 htl)) 2
  have hv'v : ∀ k, coarseDeviation μ c' hc'pos (fun n => t * a n) (fun n => t⁻¹ * b n) k ≤
      ENNReal.ofReal (M ^ 2) * coarseDeviation μ c hc a b k := fun k =>
    (hN1.2 k).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hmaxM) _)
  set n₁ : ℕ := n₀ + ⌈C₁W * Real.log (2 + M)⌉₊ with hn₁
  have hfl : ∀ ℓ k : ℕ, n₁ ≤ ℓ → ℓ ≤ k →
      coarseDeviation μ c' hc'pos (fun n => t * a n) (fun n => t⁻¹ * b n) k ≤
        ENNReal.ofReal (M ^ 4 * Kb * ((t * a ℓ - (t⁻¹ * b ℓ)⁻¹) ^ 2 +
          (3 : ℝ) ^ (-((d : ℝ) * ((k : ℝ) - ℓ))))) := fun ℓ k hℓ hℓk =>
    normalized_fluct_bound hM1 htl hKb0 (Real.rpow_nonneg (by norm_num) _) (hδ0 ℓ) (hδ'eq ℓ)
      (hv'v k) (hKb hR μ c hc hcm hlaw a b hab hbd hanta hantb ℓ k hℓk (hRℓ ℓ (by omega)))
  have hrec2 := recursion_of_weak_two (κ₀ := κ₀) (θ := (d : ℝ)) (C₂ := max C₂W 1)
    (K := M ^ 4 * Kb) (le_max_right _ _) (by positivity) n₁
    (fun k => t * a k - (t⁻¹ * b k)⁻¹)
    (fun k => coarseDeviation μ c' hc'pos (fun n => t * a n) (fun n => t⁻¹ * b n) k) hδ'anti hfl
    (fun m hm => (hweak2 m hm).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _))
  have hε' : t * (a n₁ - (b n₁)⁻¹) ≤ ε₁ :=
    calc t * (a n₁ - (b n₁)⁻¹) ≤ M * (a n₀ - (b n₀)⁻¹) :=
          mul_le_mul htu (hδanti (by omega)) (hδ0 _) hM0.le
      _ ≤ M * (min ε₀ ε₁ / M) := mul_le_mul_of_nonneg_left hδn₀ hM0.le
      _ = min ε₀ ε₁ := by field_simp
      _ ≤ ε₁ := min_le_right _ _
  have hE := hE2K (fun j => t * a (n₁ + j) - (t⁻¹ * b (n₁ + j))⁻¹)
    (fun j l hjl => hδ'anti (Nat.add_le_add_left hjl n₁)) (fun j => hδ'0 _)
    (by
      show t * a (n₁ + 0) - (t⁻¹ * b (n₁ + 0))⁻¹ ≤ ε₁
      rw [Nat.add_zero, hδ'eq]
      exact hε') hrec2
  -- Step 4: undoing the normalization
  have hMt : 1 ≤ M * t := by
    have := mul_le_mul_of_nonneg_left htl hM0.le
    rwa [mul_inv_cancel₀ hM0.ne'] at this
  have hgap : ∀ m, n₁ ≤ m → a m - (b m)⁻¹ ≤ M * C₁' * ϱ ^ (m - n₁) := fun m hm => by
    have h1 : t * a (n₁ + (m - n₁)) - (t⁻¹ * b (n₁ + (m - n₁)))⁻¹ ≤ C₁' * ϱ ^ (m - n₁) :=
      hE (m - n₁)
    rw [show n₁ + (m - n₁) = m by omega, hδ'eq] at h1
    calc a m - (b m)⁻¹ ≤ M * (t * (a m - (b m)⁻¹)) := by nlinarith [hδ0 m]
      _ ≤ M * (C₁' * ϱ ^ (m - n₁)) := mul_le_mul_of_nonneg_left h1 hM0.le
      _ = M * C₁' * ϱ ^ (m - n₁) := by ring
  have hfin := gap_decay_of_entry (r := r) (S := N + ⌈C₁W * Real.log (2 + M)⌉₊) (n₁ := n₁)
    hϱ0 hϱ1 hM0.le (by omega) (δ := fun m => a m - (b m)⁻¹) hδM hgap hrn
  exact hfin.trans (mul_le_mul_of_nonneg_left
    (pow_sub_le_three_rpow_neg hϱ0 (min_le_left _ _) hrn) (by positivity))

end LatticeHC

end
