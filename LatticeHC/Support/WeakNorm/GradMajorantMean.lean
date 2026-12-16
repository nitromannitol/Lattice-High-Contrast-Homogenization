import LatticeHC.Support.AppendixA.RateProviders
import LatticeHC.Support.WeakNorm.DeviationMean
import LatticeHC.Support.WeakNorm.JDefect
import LatticeHC.Support.WeakNorm.Maximal
import LatticeHC.Support.WeakNorm.MeansGlue
import LatticeHC.Support.WeakNorm.ScaleSum
import LatticeHC.Support.WeakNorm.TailMean

/-!
# The expected gradient majorant is small

For a law of range `R < 3^ℓ` with constant `M`, `ℓ ≤ n`, a unit `p` and `q = b_n^{-1}p`, `E G' ≤
C(Σ_{k=ℓ}^n 3^{−(n−k)/2}(v_k + δ_k − δ_n) + 3^{−(n−ℓ)/2})`: the deviation terms are controlled by
`v_k` and `δ_k − δ_n` through the monotone bounded means, the maximal terms by concentration above
`ℓ` and crudely below, and the tail by `3^{−n/2}`.
-/

open LatticeProb Matrix Finset MeasureTheory

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- The squared relative gap of the means `b_k/b_n − 1` is at most `M^5` times the increment of
`δ = a − b⁻¹` (for `a` and `b` antitone, bounded above by `M` and `b` bounded below by `M⁻¹`). -/
theorem sq_div_sub_one_le_pow_five_mul {M ak an bk bn : ℝ} (hM : 1 ≤ M) (hbn : M⁻¹ ≤ bn)
    (hbk : bn ≤ bk) (hbkM : bk ≤ M) (han : an ≤ ak) :
    (bk / bn - 1) ^ 2 ≤ M ^ 5 * (ak - bk⁻¹ - (an - bn⁻¹)) := by
  have hM0 : 0 < M := by linarith
  have hbn0 : 0 < bn := lt_of_lt_of_le (inv_pos.2 hM0) hbn
  have hbk0 : 0 < bk := hbn0.trans_le hbk
  have hbnM : bn ≤ M := hbk.trans hbkM
  have hinv : bn⁻¹ ≤ M := by
    rw [inv_le_comm₀ hbn0 hM0]
    exact hbn
  have hu0 : 0 ≤ bk - bn := sub_nonneg.2 hbk
  have hu : bk - bn ≤ M ^ 2 * (bn⁻¹ - bk⁻¹) := by
    rw [inv_sub_inv hbn0.ne' hbk0.ne', ← mul_div_assoc, le_div_iff₀ (by positivity)]
    have : bn * bk ≤ M ^ 2 := by nlinarith
    nlinarith
  have h1 : bk / bn - 1 = (bk - bn) * bn⁻¹ := by
    field_simp
  have h2 : (bk - bn) ^ 2 ≤ M * (bk - bn) := by nlinarith
  have h3 : bn⁻¹ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (inv_nonneg.2 hbn0.le) hinv 2
  have h4 : (bk / bn - 1) ^ 2 ≤ M ^ 3 * (bk - bn) := by
    rw [h1, mul_pow]
    calc (bk - bn) ^ 2 * bn⁻¹ ^ 2 ≤ (M * (bk - bn)) * M ^ 2 :=
          mul_le_mul h2 h3 (by positivity) (by positivity)
      _ = M ^ 3 * (bk - bn) := by ring
  have h5 : bn⁻¹ - bk⁻¹ ≤ ak - bk⁻¹ - (an - bn⁻¹) := by linarith
  calc (bk / bn - 1) ^ 2 ≤ M ^ 3 * (bk - bn) := h4
    _ ≤ M ^ 3 * (M ^ 2 * (bn⁻¹ - bk⁻¹)) := by gcongr
    _ ≤ M ^ 3 * (M ^ 2 * (ak - bk⁻¹ - (an - bn⁻¹))) := by gcongr
    _ = M ^ 5 * (ak - bk⁻¹ - (an - bn⁻¹)) := by ring

/-- The mean of the additivity defect, `((a_k − a_n) + (b_k − b_n) b_n⁻²)/2`, is at most
`M^4` times the increment of `δ = a − b⁻¹`. -/
theorem defect_mean_le_pow_four_mul {M ak an bk bn : ℝ} (hM : 1 ≤ M) (hbn : M⁻¹ ≤ bn)
    (hbk : bn ≤ bk) (hbkM : bk ≤ M) (han : an ≤ ak) :
    ((ak - an) * 1 + (bk - bn) * (bn⁻¹ * bn⁻¹)) / 2 ≤
      M ^ 4 * (ak - bk⁻¹ - (an - bn⁻¹)) := by
  have hM0 : 0 < M := by linarith
  have hbn0 : 0 < bn := lt_of_lt_of_le (inv_pos.2 hM0) hbn
  have hbk0 : 0 < bk := hbn0.trans_le hbk
  have hbnM : bn ≤ M := hbk.trans hbkM
  have hinv : bn⁻¹ ≤ M := by
    rw [inv_le_comm₀ hbn0 hM0]
    exact hbn
  have hu0 : 0 ≤ bk - bn := sub_nonneg.2 hbk
  have hu : bk - bn ≤ M ^ 2 * (bn⁻¹ - bk⁻¹) := by
    rw [inv_sub_inv hbn0.ne' hbk0.ne', ← mul_div_assoc, le_div_iff₀ (by positivity)]
    have : bn * bk ≤ M ^ 2 := by nlinarith
    nlinarith
  have h3 : bn⁻¹ * bn⁻¹ ≤ M ^ 2 := by nlinarith [inv_nonneg.2 hbn0.le]
  have h6 : 0 ≤ bn⁻¹ - bk⁻¹ := by
    rw [sub_nonneg]
    exact inv_anti₀ hbn0 hbk
  have h7 : (bk - bn) * (bn⁻¹ * bn⁻¹) ≤ M ^ 4 * (bn⁻¹ - bk⁻¹) := by
    calc (bk - bn) * (bn⁻¹ * bn⁻¹) ≤ (M ^ 2 * (bn⁻¹ - bk⁻¹)) * M ^ 2 :=
          mul_le_mul hu h3 (by positivity) (by positivity)
      _ = M ^ 4 * (bn⁻¹ - bk⁻¹) := by ring
  have hM4 : 1 ≤ M ^ 4 := one_le_pow₀ hM
  have ha0 : 0 ≤ ak - an := sub_nonneg.2 han
  nlinarith

/-- The scale weight times the concentrated maximal factor decays in both the distance `s` to the
top scale and the distance `t` above the range scale (for `d ≥ 2`). -/
theorem inv_pow_mul_rpow_mul_rpow_le (d : ℕ) (hd : 2 ≤ d) (s t : ℕ) :
    ((3 : ℝ) ^ s)⁻¹ * (3 : ℝ) ^ ((d : ℝ) * (s : ℝ) / (4 * ((d : ℝ) + 1))) *
        (3 : ℝ) ^ (-((d : ℝ) * (t : ℝ) / 2)) ≤
      (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((s : ℝ) + t))) * (3 : ℝ) ^ (-((1 / 4 : ℝ) * s)) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have h3 : ((3 : ℝ) ^ s)⁻¹ = (3 : ℝ) ^ (-(s : ℝ)) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
  rw [h3, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num),
    ← Real.rpow_add (by norm_num)]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have h4 : (d : ℝ) * s / (4 * ((d : ℝ) + 1)) ≤ s / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have h5 : t ≤ (d : ℝ) * t / 2 := by nlinarith
  nlinarith

/-- The scale weight times the crude maximal factor decays in the distance `s` to the top scale,
and at least like the distance `z ≤ s` to the range scale. -/
theorem inv_pow_mul_rpow_le (d : ℕ) (s : ℕ) {z : ℝ} (hzs : z ≤ s) :
    ((3 : ℝ) ^ s)⁻¹ * (3 : ℝ) ^ ((d : ℝ) * (s : ℝ) / (4 * ((d : ℝ) + 1))) ≤
      (3 : ℝ) ^ (-((1 / 2 : ℝ) * z)) * (3 : ℝ) ^ (-((1 / 4 : ℝ) * s)) := by
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have h3 : ((3 : ℝ) ^ s)⁻¹ = (3 : ℝ) ^ (-(s : ℝ)) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
  rw [h3, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have h4 : (d : ℝ) * s / (4 * ((d : ℝ) + 1)) ≤ s / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    nlinarith
  nlinarith

/-- The scale weight `3^{−s}` is at most `3^{−s/2}`. -/
theorem inv_pow_le_rpow_half (s : ℕ) :
    ((3 : ℝ) ^ s)⁻¹ ≤ (3 : ℝ) ^ (-((1 / 2 : ℝ) * s)) := by
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  rw [← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  linarith

/-- The geometric sum `Σ_{k ≤ n} 3^{−(n−k)/4}` is bounded by a constant. -/
theorem sum_range_rpow_neg_quarter_le (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (3 : ℝ) ^ (-((1 / 4 : ℝ) * ((n - k : ℕ) : ℝ))) ≤
      (1 - (3 : ℝ) ^ (-(1 / 4 : ℝ)))⁻¹ := by
  have hr0 : (0 : ℝ) ≤ (3 : ℝ) ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg (by norm_num) _
  have hr1 : (3 : ℝ) ^ (-(1 / 4 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hf : ∀ s : ℕ, (3 : ℝ) ^ (-((1 / 4 : ℝ) * (s : ℝ))) = ((3 : ℝ) ^ (-(1 / 4 : ℝ))) ^ s := by
    intro s
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    ring_nf
  rw [Finset.sum_congr rfl fun k _ => hf (n - k)]
  have h := sum_Ico_pow_sub_le hr0 hr1 (a := 0) (b := n + 1) (n := n) le_rfl
  simpa only [← Finset.range_eq_Ico, Nat.sub_self, pow_zero, one_div] using h

section MajorantHelpers

variable {d : ℕ}

/-- The average over the subcubes of scale `k` of `|B_Q q − p|²` is measurable in the
environment. -/
theorem measurable_avg_deviation {Ω : Type*} [MeasurableSpace Ω] {c : Ω → Edge d → ℝ}
    (hc : ∀ ω e, 0 < c ω e) (hcm : ∀ e, Measurable fun ω => c ω e) (n k : ℕ)
    (p q : Fin d → ℝ) :
    Measurable fun ω => ((triadicIndex d (n - k)).card : ℝ)⁻¹ *
      ∑ y ∈ triadicIndex d (n - k),
        (coarseB (c ω) (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc ω e) *ᵥ q - p) ⬝ᵥ
          (coarseB (c ω) (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc ω e) *ᵥ q - p) := by
  refine measurable_const.mul (Finset.measurable_sum _ fun y _ => ?_)
  have hv : ∀ i, Measurable fun ω =>
      (coarseB (c ω) (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc ω e) *ᵥ q - p) i := by
    intro i
    simp only [Pi.sub_apply]
    have hm := measurable_mulVec_apply (v := fun _ => q)
      (measurable_coarseB_cube hcm hc (triadicCorner 0 k y) (3 ^ k))
      (fun j => measurable_const) i
    exact hm.sub measurable_const
  exact measurable_dotProduct_apply hv hv

/-- A finite sum of extended nonnegative reals dominates `ofReal` of the sum of reals. -/
theorem ofReal_sum_le_sum_ofReal {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ENNReal.ofReal (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ENNReal.ofReal (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ENNReal.ofReal_add_le.trans (add_le_add le_rfl ih)

/-- **One scale of the majorant**: `E (2A + 4 mt·jd)/X ≤ X⁻¹ (2 E A + 4 E mt·jd)`. -/
theorem lintegral_ofReal_summand_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A mt jd : Ω → ℝ} (hm : Measurable fun ω => mt ω * jd ω) {X : ℝ} (hX : 0 ≤ X) :
    ∫⁻ ω, ENNReal.ofReal ((2 * A ω + 4 * mt ω * jd ω) / X) ∂μ ≤
      ENNReal.ofReal X⁻¹ * (2 * ∫⁻ ω, ENNReal.ofReal (A ω) ∂μ +
        4 * ∫⁻ ω, ENNReal.ofReal (mt ω * jd ω) ∂μ) := by
  have hpt : ∀ ω, ENNReal.ofReal ((2 * A ω + 4 * mt ω * jd ω) / X) ≤
      ENNReal.ofReal X⁻¹ * (2 * ENNReal.ofReal (A ω) +
        4 * ENNReal.ofReal (mt ω * jd ω)) := by
    intro ω
    rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.2 hX)]
    gcongr
    refine ENNReal.ofReal_add_le.trans (le_of_eq ?_)
    rw [mul_assoc, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
  have hg : Measurable fun ω => 4 * ENNReal.ofReal (mt ω * jd ω) :=
    (ENNReal.measurable_ofReal.comp hm).const_mul 4
  calc ∫⁻ ω, ENNReal.ofReal ((2 * A ω + 4 * mt ω * jd ω) / X) ∂μ
      ≤ ∫⁻ ω, ENNReal.ofReal X⁻¹ * (2 * ENNReal.ofReal (A ω) +
        4 * ENNReal.ofReal (mt ω * jd ω)) ∂μ := lintegral_mono hpt
    _ = ENNReal.ofReal X⁻¹ * ∫⁻ ω, (2 * ENNReal.ofReal (A ω) +
        4 * ENNReal.ofReal (mt ω * jd ω)) ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = _ := by
        rw [lintegral_add_right _ hg, lintegral_const_mul' _ _ (by simp),
          lintegral_const_mul' _ _ (by simp)]

/-- **The expected gradient majorant is at most the sum over scales of the weighted expectations
of its terms**, plus the expected tail: Tonelli on the finite sum over scales. -/
theorem lintegral_gradMajorant_le_sum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Ω → Edge d → ℝ} (hc : ∀ ω e, 0 < c ω e) (hcm : ∀ e, Measurable fun ω => c ω e)
    (n : ℕ) (p q : Fin d → ℝ) :
    ∫⁻ ω, ENNReal.ofReal (gradMajorant (c ω) (hc ω) n p q) ∂μ ≤
      ∑ k ∈ range (n + 1), ENNReal.ofReal (((3 : ℝ) ^ (n - k))⁻¹) *
        (2 * ∫⁻ ω, ENNReal.ofReal (((triadicIndex d (n - k)).card : ℝ)⁻¹ *
            ∑ y ∈ triadicIndex d (n - k),
              (coarseB (c ω) (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc ω e) *ᵥ q - p) ⬝ᵥ
                (coarseB (c ω) (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc ω e) *ᵥ q - p)) ∂μ +
          4 * ∫⁻ ω, ENNReal.ofReal (maxTraceB (c ω) (hc ω) n k *
            jDefect (c ω) (hc ω) n k p q) ∂μ) +
        ∫⁻ ω, ENNReal.ofReal
          (((edgesOf (0 : Site d) (3 ^ n)).sup fun e => (c ω e)⁻¹.toNNReal : NNReal) *
            (2 * jValue (c ω) 0 (3 ^ n) (fun e _ => hc ω e) p q) / (3 : ℝ) ^ n) ∂μ := by
  have hsm : ∀ k ∈ range (n + 1), Measurable fun ω => ENNReal.ofReal
      ((2 * (((triadicIndex d (n - k)).card : ℝ)⁻¹ * ∑ y ∈ triadicIndex d (n - k),
          (coarseB (c ω) (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc ω e) *ᵥ q - p) ⬝ᵥ
            (coarseB (c ω) (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc ω e) *ᵥ q - p)) +
        4 * maxTraceB (c ω) (hc ω) n k * jDefect (c ω) (hc ω) n k p q) / (3 : ℝ) ^ (n - k)) := by
    intro k _
    refine ENNReal.measurable_ofReal.comp (Measurable.div_const (Measurable.add ?_ ?_) _)
    · exact measurable_const.mul (measurable_avg_deviation hc hcm n k p q)
    · exact (measurable_const.mul (measurable_maxTraceB hcm hc n k)).mul
        (measurable_jDefect hcm hc n k p q)
  have hpt : ∀ ω, ENNReal.ofReal (gradMajorant (c ω) (hc ω) n p q) ≤
      ∑ k ∈ range (n + 1), ENNReal.ofReal
        ((2 * (((triadicIndex d (n - k)).card : ℝ)⁻¹ * ∑ y ∈ triadicIndex d (n - k),
          (coarseB (c ω) (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc ω e) *ᵥ q - p) ⬝ᵥ
            (coarseB (c ω) (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc ω e) *ᵥ q - p)) +
        4 * maxTraceB (c ω) (hc ω) n k * jDefect (c ω) (hc ω) n k p q) / (3 : ℝ) ^ (n - k)) +
        ENNReal.ofReal
          (((edgesOf (0 : Site d) (3 ^ n)).sup fun e => (c ω e)⁻¹.toNNReal : NNReal) *
            (2 * jValue (c ω) 0 (3 ^ n) (fun e _ => hc ω e) p q) / (3 : ℝ) ^ n) := by
    intro ω
    unfold gradMajorant
    exact ENNReal.ofReal_add_le.trans (add_le_add (ofReal_sum_le_sum_ofReal _ _) le_rfl)
  calc ∫⁻ ω, ENNReal.ofReal (gradMajorant (c ω) (hc ω) n p q) ∂μ
      ≤ ∫⁻ ω, (∑ k ∈ range (n + 1), ENNReal.ofReal
        ((2 * (((triadicIndex d (n - k)).card : ℝ)⁻¹ * ∑ y ∈ triadicIndex d (n - k),
          (coarseB (c ω) (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc ω e) *ᵥ q - p) ⬝ᵥ
            (coarseB (c ω) (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc ω e) *ᵥ q - p)) +
        4 * maxTraceB (c ω) (hc ω) n k * jDefect (c ω) (hc ω) n k p q) / (3 : ℝ) ^ (n - k)) +
        ENNReal.ofReal
          (((edgesOf (0 : Site d) (3 ^ n)).sup fun e => (c ω e)⁻¹.toNNReal : NNReal) *
            (2 * jValue (c ω) 0 (3 ^ n) (fun e _ => hc ω e) p q) / (3 : ℝ) ^ n)) ∂μ :=
        lintegral_mono hpt
    _ = ∑ k ∈ range (n + 1), ∫⁻ ω, ENNReal.ofReal
        ((2 * (((triadicIndex d (n - k)).card : ℝ)⁻¹ * ∑ y ∈ triadicIndex d (n - k),
          (coarseB (c ω) (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc ω e) *ᵥ q - p) ⬝ᵥ
            (coarseB (c ω) (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc ω e) *ᵥ q - p)) +
        4 * maxTraceB (c ω) (hc ω) n k * jDefect (c ω) (hc ω) n k p q) / (3 : ℝ) ^ (n - k)) ∂μ +
        ∫⁻ ω, ENNReal.ofReal
          (((edgesOf (0 : Site d) (3 ^ n)).sup fun e => (c ω e)⁻¹.toNNReal : NNReal) *
            (2 * jValue (c ω) 0 (3 ^ n) (fun e _ => hc ω e) p q) / (3 : ℝ) ^ n) ∂μ := by
        rw [lintegral_add_left (Finset.measurable_sum _ hsm), lintegral_finsetSum _ hsm]
    _ ≤ _ := by
        refine add_le_add (Finset.sum_le_sum fun k _ => ?_) le_rfl
        exact lintegral_ofReal_summand_le (A := fun ω => ((triadicIndex d (n - k)).card : ℝ)⁻¹ *
            ∑ y ∈ triadicIndex d (n - k),
              (coarseB (c ω) (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc ω e) *ᵥ q - p) ⬝ᵥ
                (coarseB (c ω) (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc ω e) *ᵥ q - p))
          (mt := fun ω => maxTraceB (c ω) (hc ω) n k) (jd := fun ω => jDefect (c ω) (hc ω) n k p q)
          ((measurable_maxTraceB hcm hc n k).mul (measurable_jDefect hcm hc n k p q))
          (by positivity)

/-- A numeral `n ≥ 2` times `ENNReal.ofReal x` is `ENNReal.ofReal (n * x)`; this is
`ENNReal.ofReal_mul` together with `ENNReal.ofReal_ofNat`. -/
theorem _root_.ENNReal.ofNat_mul_ofReal (n : ℕ) [n.AtLeastTwo] (x : ℝ) :
    (ofNat(n) : ENNReal) * ENNReal.ofReal x = ENNReal.ofReal (ofNat(n) * x) := by
  rw [← ENNReal.ofReal_ofNat n, ← ENNReal.ofReal_mul (Nat.ofNat_nonneg n)]

/-- **Combining the deviation and concentrated maximal bounds of one scale** (`ℓ ≤ k`): given
`I ≤ W (2 I_avg + 4 I_mj)`, `I_avg ≤ 2M² v + 2M⁵ D`, `I_jd ≤ M⁴ D` and
`I_mj ≤ dM I_jd + ε`, the scale term is at most `W K (v + D) + 4 W ε`, `K = 4M² + 4M⁵(1 + d)`. -/
theorem summand_le_conc {I Iavg Imj Ijd v : ENNReal} {W ε D M : ℝ} (d : ℕ)
    (hW : 0 ≤ W) (hD : 0 ≤ D) (hM : 1 ≤ M)
    (hI : I ≤ ENNReal.ofReal W * (2 * Iavg + 4 * Imj))
    (hIavg : Iavg ≤ ENNReal.ofReal (2 * M ^ 2) * v + ENNReal.ofReal (2 * M ^ 5 * D))
    (hIjd : Ijd ≤ ENNReal.ofReal (M ^ 4 * D))
    (hImj : Imj ≤ ENNReal.ofReal (d * M) * Ijd + ENNReal.ofReal ε) :
    I ≤ ENNReal.ofReal (W * (4 * M ^ 2 + 4 * M ^ 5 * (1 + d))) * (v + ENNReal.ofReal D) +
      ENNReal.ofReal (W * (4 * ε)) := by
  have hM0 : 0 ≤ M := by linarith
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h2 : 2 * Iavg ≤ ENNReal.ofReal (4 * M ^ 2) * v + ENNReal.ofReal (4 * M ^ 5 * D) := by
    calc 2 * Iavg ≤ 2 * (ENNReal.ofReal (2 * M ^ 2) * v + ENNReal.ofReal (2 * M ^ 5 * D)) := by
          gcongr
      _ = ENNReal.ofReal (4 * M ^ 2) * v + ENNReal.ofReal (4 * M ^ 5 * D) := by
          have e1 : 2 * (2 * M ^ 2) = 4 * M ^ 2 := by ring
          have e2 : 2 * (2 * M ^ 5 * D) = 4 * M ^ 5 * D := by ring
          rw [mul_add, ← mul_assoc, ENNReal.ofNat_mul_ofReal 2, ENNReal.ofNat_mul_ofReal 2, e1, e2]
  have h4 : 4 * Imj ≤ ENNReal.ofReal (4 * (d * M) * (M ^ 4 * D)) + ENNReal.ofReal (4 * ε) := by
    have h3 : Imj ≤ ENNReal.ofReal (d * M) * ENNReal.ofReal (M ^ 4 * D) +
        ENNReal.ofReal ε := hImj.trans (add_le_add (by gcongr) le_rfl)
    calc 4 * Imj ≤ 4 * (ENNReal.ofReal (d * M) * ENNReal.ofReal (M ^ 4 * D) +
          ENNReal.ofReal ε) := by gcongr
      _ = ENNReal.ofReal (4 * (d * M) * (M ^ 4 * D)) + ENNReal.ofReal (4 * ε) := by
          rw [mul_add, ← mul_assoc, ENNReal.ofNat_mul_ofReal 4, ENNReal.ofNat_mul_ofReal 4,
            ← ENNReal.ofReal_mul (by positivity)]
  have hK : ENNReal.ofReal (4 * M ^ 2) ≤ ENNReal.ofReal (4 * M ^ 2 + 4 * M ^ 5 * (1 + d)) :=
    ENNReal.ofReal_le_ofReal (by
      have : 0 ≤ 4 * M ^ 5 * (1 + d) := by positivity
      linarith)
  have hK2 : ENNReal.ofReal (4 * M ^ 5 * D + 4 * (d * M) * (M ^ 4 * D)) ≤
      ENNReal.ofReal (4 * M ^ 2 + 4 * M ^ 5 * (1 + d)) * ENNReal.ofReal D := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : 0 ≤ 4 * M ^ 2 := by positivity
    have h5 : 4 * M ^ 5 * D + 4 * (d * M) * (M ^ 4 * D) = 4 * M ^ 5 * (1 + d) * D := by ring
    rw [h5]
    exact mul_le_mul_of_nonneg_right (by linarith) hD
  calc I ≤ ENNReal.ofReal W * (2 * Iavg + 4 * Imj) := hI
    _ ≤ ENNReal.ofReal W * ((ENNReal.ofReal (4 * M ^ 2) * v + ENNReal.ofReal (4 * M ^ 5 * D)) +
        (ENNReal.ofReal (4 * (d * M) * (M ^ 4 * D)) + ENNReal.ofReal (4 * ε))) := by
        gcongr
    _ = ENNReal.ofReal W * (ENNReal.ofReal (4 * M ^ 2) * v +
          ENNReal.ofReal (4 * M ^ 5 * D + 4 * (d * M) * (M ^ 4 * D)) +
          ENNReal.ofReal (4 * ε)) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity)]
        ring
    _ ≤ ENNReal.ofReal W * (ENNReal.ofReal (4 * M ^ 2 + 4 * M ^ 5 * (1 + d)) * (v +
          ENNReal.ofReal D) + ENNReal.ofReal (4 * ε)) := by
        gcongr
        rw [mul_add]
        exact add_le_add (by gcongr) hK2
    _ = _ := by
        rw [mul_add, ← mul_assoc, ← ENNReal.ofReal_mul hW, ← ENNReal.ofReal_mul hW]

/-- **Combining the deviation and crude maximal bounds of one scale** (`k < ℓ`): given
`I ≤ W (2 I_avg + 4 I_mj)`, `I_avg ≤ 2M² v + 2M⁵ D` with `D ≤ M`, `v ≤ Cv` and `I_mj ≤ ε`, the
scale term is at most `W (4M² Cv + 4M⁶ + 4ε)`. -/
theorem summand_le_crude {I Iavg Imj v : ENNReal} {W ε D M Cv : ℝ} (hW : 0 ≤ W) (hCv : 0 ≤ Cv)
    (hε : 0 ≤ ε)
    (hM : 1 ≤ M) (hDM : D ≤ M)
    (hI : I ≤ ENNReal.ofReal W * (2 * Iavg + 4 * Imj))
    (hIavg : Iavg ≤ ENNReal.ofReal (2 * M ^ 2) * v + ENNReal.ofReal (2 * M ^ 5 * D))
    (hv : v ≤ ENNReal.ofReal Cv) (hImj : Imj ≤ ENNReal.ofReal ε) :
    I ≤ ENNReal.ofReal (W * (4 * M ^ 2 * Cv + 4 * M ^ 6 + 4 * ε)) := by
  have hM0 : 0 ≤ M := by linarith
  have h2 : 2 * Iavg ≤ ENNReal.ofReal (4 * M ^ 2 * Cv) + ENNReal.ofReal (4 * M ^ 6) := by
    calc 2 * Iavg ≤ 2 * (ENNReal.ofReal (2 * M ^ 2) * ENNReal.ofReal Cv +
          ENNReal.ofReal (2 * M ^ 6)) := by
          refine mul_le_mul_right ?_ _
          refine hIavg.trans (add_le_add (by gcongr) (ENNReal.ofReal_le_ofReal ?_))
          have : 2 * M ^ 5 * D ≤ 2 * M ^ 5 * M := by gcongr
          linarith [show 2 * M ^ 5 * M = 2 * M ^ 6 by ring]
      _ = ENNReal.ofReal (4 * M ^ 2 * Cv) + ENNReal.ofReal (4 * M ^ 6) := by
          rw [mul_add, ← mul_assoc, ENNReal.ofNat_mul_ofReal 2,
            ← ENNReal.ofReal_mul (by positivity), ENNReal.ofNat_mul_ofReal 2]
          congr 2 <;> ring
  have h4 : 4 * Imj ≤ ENNReal.ofReal (4 * ε) := by
    rw [← ENNReal.ofNat_mul_ofReal 4]
    gcongr
  calc I ≤ ENNReal.ofReal W * (2 * Iavg + 4 * Imj) := hI
    _ ≤ ENNReal.ofReal W * ((ENNReal.ofReal (4 * M ^ 2 * Cv) + ENNReal.ofReal (4 * M ^ 6)) +
        ENNReal.ofReal (4 * ε)) := by gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hW]

/-- **The sum over scales**: if the `k`-th term is at most `C₁ 3^{−(n−k)/2} V_k` for `k ≥ ℓ` plus
`C₂ 3^{−(n−ℓ)/2} 3^{−(n−k)/4}`, the sum over `k ≤ n` is at most `C₁ Σ_{k ≥ ℓ} 3^{−(n−k)/2} V_k`
plus a constant times `3^{−(n−ℓ)/2}`. -/
theorem sum_summand_le_target {n ℓ : ℕ} {I V : ℕ → ENNReal} {C₁ C₂ : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (h : ∀ k ∈ range (n + 1), I k ≤
      (if ℓ ≤ k then
        ENNReal.ofReal (C₁ * (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - k)))) * V k else 0) +
        ENNReal.ofReal (C₂ * (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - ℓ))) *
          (3 : ℝ) ^ (-((1 / 4 : ℝ) * ((n - k : ℕ) : ℝ))))) :
    ∑ k ∈ range (n + 1), I k ≤
      ENNReal.ofReal C₁ * ∑ k ∈ Icc ℓ n,
        ENNReal.ofReal ((3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - k)))) * V k +
      ENNReal.ofReal (C₂ * (1 - (3 : ℝ) ^ (-(1 / 4 : ℝ)))⁻¹ *
        (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - ℓ)))) := by
  have hw : (0 : ℝ) ≤ (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - ℓ))) := Real.rpow_nonneg (by norm_num) _
  have hg : ∀ k : ℕ, (0 : ℝ) ≤ (3 : ℝ) ^ (-((1 / 4 : ℝ) * ((n - k : ℕ) : ℝ))) :=
    fun k => Real.rpow_nonneg (by norm_num) _
  have hfil : (range (n + 1)).filter (fun k => ℓ ≤ k) = Icc ℓ n := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    omega
  calc ∑ k ∈ range (n + 1), I k
      ≤ ∑ k ∈ range (n + 1), ((if ℓ ≤ k then
        ENNReal.ofReal (C₁ * (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - k)))) * V k else 0) +
        ENNReal.ofReal (C₂ * (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - ℓ))) *
          (3 : ℝ) ^ (-((1 / 4 : ℝ) * ((n - k : ℕ) : ℝ))))) := Finset.sum_le_sum h
    _ = ∑ k ∈ Icc ℓ n, ENNReal.ofReal (C₁ * (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - k)))) * V k +
        ∑ k ∈ range (n + 1), ENNReal.ofReal (C₂ * (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - ℓ))) *
          (3 : ℝ) ^ (-((1 / 4 : ℝ) * ((n - k : ℕ) : ℝ)))) := by
        rw [Finset.sum_add_distrib, ← hfil, Finset.sum_filter]
    _ ≤ _ := by
        refine add_le_add ?_ ?_
        · rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun k _ => ?_
          rw [ENNReal.ofReal_mul hC₁, mul_assoc]
        · rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← Finset.mul_sum]
          have := sum_range_rpow_neg_quarter_le n
          calc C₂ * (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - ℓ))) *
                ∑ k ∈ range (n + 1), (3 : ℝ) ^ (-((1 / 4 : ℝ) * ((n - k : ℕ) : ℝ)))
              ≤ C₂ * (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - ℓ))) *
                (1 - (3 : ℝ) ^ (-(1 / 4 : ℝ)))⁻¹ := by gcongr
            _ = _ := by ring

/-- The scale weight `3^{−(n−k)}` as an `rpow` with the real exponent `n − k`. -/
theorem inv_pow_sub_le_rpow {n k : ℕ} (hkn : k ≤ n) :
    ((3 : ℝ) ^ (n - k))⁻¹ ≤ (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - k))) := by
  have := inv_pow_le_rpow_half (n - k)
  rwa [Nat.cast_sub hkn] at this

/-- **The `k`-th term of the sum for `ℓ ≤ k`** (the deviation bound, the mean of the additivity
defect and the concentrated maximal bound combined): in the target form
`K 3^{−(n−k)/2}(v_k + δ_k − δ_n) + C₂ 3^{−(n−ℓ)/2} 3^{−(n−k)/4}`. -/
theorem summand_le_target_conc {I Iavg Imj Ijd v : ENNReal} {d : ℕ} (hd : 2 ≤ d)
    {M Cc C₂ ak an bk bn : ℝ} {n k ℓ : ℕ} (hℓk : ℓ ≤ k) (hkn : k ≤ n) (hM : 1 ≤ M)
    (hCc : 0 ≤ Cc) (hC₂ : 4 * Cc ≤ C₂) (hbn : M⁻¹ ≤ bn) (hbk : bn ≤ bk) (hbkM : bk ≤ M)
    (han : an ≤ ak)
    (hI : I ≤ ENNReal.ofReal (((3 : ℝ) ^ (n - k))⁻¹) * (2 * Iavg + 4 * Imj))
    (hIavg : Iavg ≤ ENNReal.ofReal (2 / bn ^ 2) * v + ENNReal.ofReal (2 * (bk / bn - 1) ^ 2))
    (hIjd : Ijd ≤ ENNReal.ofReal (((ak - an) * 1 + (bk - bn) * (bn⁻¹ * bn⁻¹)) / 2))
    (hImj : Imj ≤ ENNReal.ofReal (d * M) * Ijd + ENNReal.ofReal (Cc *
      (3 : ℝ) ^ ((d : ℝ) * ((n - k : ℕ) : ℝ) / (4 * ((d : ℝ) + 1))) *
        (3 : ℝ) ^ (-((d : ℝ) * ((k - ℓ : ℕ) : ℝ) / 2)))) :
    I ≤ ENNReal.ofReal ((4 * M ^ 2 + 4 * M ^ 5 * (1 + d)) *
          (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - k)))) *
        (v + ENNReal.ofReal (ak - bk⁻¹ - (an - bn⁻¹))) +
      ENNReal.ofReal (C₂ * (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - ℓ))) *
        (3 : ℝ) ^ (-((1 / 4 : ℝ) * ((n - k : ℕ) : ℝ)))) := by
  have hM0 : 0 < M := by linarith
  have hbn0 : 0 < bn := lt_of_lt_of_le (inv_pos.2 hM0) hbn
  have hinv : bn⁻¹ ≤ M := by
    rw [inv_le_comm₀ hbn0 hM0]
    exact hbn
  have hD0 : 0 ≤ ak - bk⁻¹ - (an - bn⁻¹) := by
    have hbk0 : 0 < bk := hbn0.trans_le hbk
    have : bn⁻¹ - bk⁻¹ ≥ 0 := sub_nonneg.2 (inv_anti₀ hbn0 hbk)
    linarith
  have h1 : 2 / bn ^ 2 ≤ 2 * M ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have h : 1 ≤ M * bn := by
      have := mul_le_mul_of_nonneg_left hbn hM0.le
      rwa [mul_inv_cancel₀ hM0.ne'] at this
    nlinarith [sq_nonneg (M * bn - 1)]
  have h2 := sq_div_sub_one_le_pow_five_mul hM hbn hbk hbkM han
  have hIavg' : Iavg ≤ ENNReal.ofReal (2 * M ^ 2) * v +
      ENNReal.ofReal (2 * M ^ 5 * (ak - bk⁻¹ - (an - bn⁻¹))) :=
    hIavg.trans (add_le_add (by gcongr) (ENNReal.ofReal_le_ofReal (by linarith)))
  have hIjd' : Ijd ≤ ENNReal.ofReal (M ^ 4 * (ak - bk⁻¹ - (an - bn⁻¹))) :=
    hIjd.trans (ENNReal.ofReal_le_ofReal (defect_mean_le_pow_four_mul hM hbn hbk hbkM han))
  have hW : 0 ≤ ((3 : ℝ) ^ (n - k))⁻¹ := by positivity
  have hmain := summand_le_conc d hW hD0 hM hI hIavg' hIjd' hImj
  refine hmain.trans (add_le_add ?_ ?_)
  · have hK0 : 0 ≤ 4 * M ^ 2 + 4 * M ^ 5 * (1 + d) := by positivity
    have hle : ENNReal.ofReal (((3 : ℝ) ^ (n - k))⁻¹ * (4 * M ^ 2 + 4 * M ^ 5 * (1 + d))) ≤
        ENNReal.ofReal ((4 * M ^ 2 + 4 * M ^ 5 * (1 + d)) *
          (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - k)))) :=
      ENNReal.ofReal_le_ofReal (by nlinarith [inv_pow_sub_le_rpow hkn])
    exact mul_le_mul' hle le_rfl
  · refine ENNReal.ofReal_le_ofReal ?_
    have h3 := inv_pow_mul_rpow_mul_rpow_le d hd (n - k) (k - ℓ)
    have hs : (((n - k : ℕ) : ℝ) + ((k - ℓ : ℕ) : ℝ)) = (n : ℝ) - ℓ := by
      rw [Nat.cast_sub hkn, Nat.cast_sub hℓk]
      ring
    rw [hs] at h3
    have h4 : 0 ≤ 4 * Cc := by positivity
    calc ((3 : ℝ) ^ (n - k))⁻¹ * (4 * (Cc * (3 : ℝ) ^ ((d : ℝ) * ((n - k : ℕ) : ℝ) /
            (4 * ((d : ℝ) + 1))) * (3 : ℝ) ^ (-((d : ℝ) * ((k - ℓ : ℕ) : ℝ) / 2))))
        = (4 * Cc) * (((3 : ℝ) ^ (n - k))⁻¹ * (3 : ℝ) ^ ((d : ℝ) * ((n - k : ℕ) : ℝ) /
            (4 * ((d : ℝ) + 1))) * (3 : ℝ) ^ (-((d : ℝ) * ((k - ℓ : ℕ) : ℝ) / 2))) := by ring
      _ ≤ (4 * Cc) * ((3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - ℓ))) *
            (3 : ℝ) ^ (-((1 / 4 : ℝ) * ((n - k : ℕ) : ℝ)))) := by gcongr
      _ ≤ C₂ * ((3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - ℓ))) *
            (3 : ℝ) ^ (-((1 / 4 : ℝ) * ((n - k : ℕ) : ℝ)))) := by gcongr
      _ = _ := by ring

/-- An affine bound with a factor `E ≥ 1` on the second term only. -/
theorem mul_add_mul_le_of_one_le {W E c₀ c₁ P : ℝ} (hW : 0 ≤ W) (hE : 1 ≤ E) (hc₀ : 0 ≤ c₀)
    (hc₁ : 0 ≤ c₁) (hP : W * E ≤ P) : W * (c₀ + c₁ * E) ≤ (c₀ + c₁) * P := by
  calc W * (c₀ + c₁ * E) = c₀ * W + c₁ * (W * E) := by ring
    _ ≤ c₀ * (W * E) + c₁ * (W * E) := by
        nlinarith [mul_nonneg (mul_nonneg hc₀ hW) (sub_nonneg.2 hE)]
    _ = (c₀ + c₁) * (W * E) := by ring
    _ ≤ (c₀ + c₁) * P := mul_le_mul_of_nonneg_left hP (by positivity)

/-- **The `k`-th term of the sum for `k < ℓ`** (the deviation bound with bounded means, the
bounded `v_k` and the crude maximal bound combined): at most `C₂ 3^{−(n−ℓ)/2} 3^{−(n−k)/4}`. -/
theorem summand_le_target_crude {I Iavg Imj v : ENNReal} {d : ℕ}
    {M Cx Cv C₂ ak an bk bn : ℝ} {n k ℓ : ℕ} (hkℓ : k < ℓ) (hℓn : ℓ ≤ n) (hM : 1 ≤ M)
    (hCx : 0 ≤ Cx) (hCv : 0 ≤ Cv) (hC₂ : 4 * M ^ 2 * Cv + 4 * M ^ 6 + 4 * Cx ≤ C₂)
    (hbn : M⁻¹ ≤ bn) (hbk : bn ≤ bk) (hbkM : bk ≤ M) (han : an ≤ ak)
    (hDM : ak - bk⁻¹ - (an - bn⁻¹) ≤ M)
    (hI : I ≤ ENNReal.ofReal (((3 : ℝ) ^ (n - k))⁻¹) * (2 * Iavg + 4 * Imj))
    (hIavg : Iavg ≤ ENNReal.ofReal (2 / bn ^ 2) * v + ENNReal.ofReal (2 * (bk / bn - 1) ^ 2))
    (hv : v ≤ ENNReal.ofReal Cv)
    (hImj : Imj ≤ ENNReal.ofReal (Cx *
      (3 : ℝ) ^ ((d : ℝ) * ((n - k : ℕ) : ℝ) / (4 * ((d : ℝ) + 1))))) :
    I ≤ ENNReal.ofReal (C₂ * (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - ℓ))) *
        (3 : ℝ) ^ (-((1 / 4 : ℝ) * ((n - k : ℕ) : ℝ)))) := by
  have hM0 : 0 < M := by linarith
  have hbn0 : 0 < bn := lt_of_lt_of_le (inv_pos.2 hM0) hbn
  have h1 : 2 / bn ^ 2 ≤ 2 * M ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have h : 1 ≤ M * bn := by
      have := mul_le_mul_of_nonneg_left hbn hM0.le
      rwa [mul_inv_cancel₀ hM0.ne'] at this
    nlinarith [sq_nonneg (M * bn - 1)]
  have h2 := sq_div_sub_one_le_pow_five_mul hM hbn hbk hbkM han
  have hIavg' : Iavg ≤ ENNReal.ofReal (2 * M ^ 2) * v +
      ENNReal.ofReal (2 * M ^ 5 * (ak - bk⁻¹ - (an - bn⁻¹))) :=
    hIavg.trans (add_le_add (by gcongr) (ENNReal.ofReal_le_ofReal (by linarith)))
  have hW : 0 ≤ ((3 : ℝ) ^ (n - k))⁻¹ := by positivity
  have hE : 1 ≤ (3 : ℝ) ^ ((d : ℝ) * ((n - k : ℕ) : ℝ) / (4 * ((d : ℝ) + 1))) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have hε : 0 ≤ Cx * (3 : ℝ) ^ ((d : ℝ) * ((n - k : ℕ) : ℝ) / (4 * ((d : ℝ) + 1))) := by
    positivity
  have hmain := summand_le_crude hW hCv hε hM hDM hI hIavg' hv hImj
  refine hmain.trans (ENNReal.ofReal_le_ofReal ?_)
  have hz : (n : ℝ) - ℓ ≤ ((n - k : ℕ) : ℝ) := by
    rw [Nat.cast_sub (hkℓ.le.trans hℓn)]
    have : (k : ℝ) + 1 ≤ ℓ := by exact_mod_cast hkℓ
    linarith
  have hP := inv_pow_mul_rpow_le d (n - k) hz
  have hc₀ : 0 ≤ 4 * M ^ 2 * Cv + 4 * M ^ 6 := by positivity
  have h5 := mul_add_mul_le_of_one_le hW hE hc₀ (by positivity : 0 ≤ 4 * Cx) hP
  calc ((3 : ℝ) ^ (n - k))⁻¹ * (4 * M ^ 2 * Cv + 4 * M ^ 6 + 4 * (Cx * (3 : ℝ) ^ ((d : ℝ) *
          ((n - k : ℕ) : ℝ) / (4 * ((d : ℝ) + 1)))))
      = ((3 : ℝ) ^ (n - k))⁻¹ * ((4 * M ^ 2 * Cv + 4 * M ^ 6) + 4 * Cx * (3 : ℝ) ^ ((d : ℝ) *
          ((n - k : ℕ) : ℝ) / (4 * ((d : ℝ) + 1)))) := by ring
    _ ≤ (4 * M ^ 2 * Cv + 4 * M ^ 6 + 4 * Cx) * ((3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - ℓ))) *
          (3 : ℝ) ^ (-((1 / 4 : ℝ) * ((n - k : ℕ) : ℝ)))) := h5
    _ ≤ C₂ * ((3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - ℓ))) *
          (3 : ℝ) ^ (-((1 / 4 : ℝ) * ((n - k : ℕ) : ℝ)))) := by gcongr
    _ = _ := by ring

/-- The tail `C/√3^n` is at most `C 3^{−(n−ℓ)/2}`. -/
theorem div_sqrt_pow_le_mul_rpow (n ℓ : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    C / Real.sqrt 3 ^ n ≤ C * (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - ℓ))) := by
  have h1 : Real.sqrt 3 ^ n = (3 : ℝ) ^ ((1 / 2 : ℝ) * n) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  rw [div_eq_mul_inv, h1, ← Real.rpow_neg (by norm_num)]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) hC
  have : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
  linarith

end MajorantHelpers

/-- **The expected gradient majorant is small**: for a law of range `R < 3^ℓ` with constant `M`, `ℓ
≤ n`, a unit `p` and `q = b_n^{-1} p`, `E G' ≤ C(Σ_{k=ℓ}^n 3^{−(n−k)/2}(v_k + δ_k − δ_n) +
3^{−(n−ℓ)/2})`: the deviation terms (`lintegral_avg_deviation_le`, with `(b_k/b_n − 1)² ≤ C(δ_k −
δ_n)`), the maximal terms (concentrated for `k ≥ ℓ`, crude for `k < ℓ`; `E jDefect_k ≤ C(δ_k −
δ_n)`), the tail, and `v_k ≤ C` for `k < ℓ`. -/
theorem exists_lintegral_gradMajorant_le {d : ℕ} (hd : 2 ≤ d) (M : ℝ) (hM : 2 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 ≤ R →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (c : Ω → Edge d → ℝ) (hc : ∀ ω e, 0 < c ω e), (∀ e, Measurable fun ω => c ω e) →
        IsFiniteRangeLaw d M R μ c → ∀ a b : ℕ → ℝ,
        (∀ n i j, ∫ ω, triadicA c hc n ω i j ∂μ = a n * (1 : Matrix (Fin d) (Fin d) ℝ) i j ∧
          ∫ ω, triadicB c hc n ω i j ∂μ = b n * (1 : Matrix (Fin d) (Fin d) ℝ) i j) →
        ∀ (ℓ n : ℕ), R < (3 : ℝ) ^ ℓ → ℓ ≤ n → ∀ p : Fin d → ℝ, p ⬝ᵥ p = 1 →
        ∫⁻ ω, ENNReal.ofReal (gradMajorant (c ω) (hc ω) n p ((b n)⁻¹ • p)) ∂μ ≤
          ENNReal.ofReal C *
            (∑ k ∈ Finset.Icc ℓ n, ENNReal.ofReal ((3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - k)))) *
                (coarseDeviation μ c hc a b k +
                  ENNReal.ofReal (a k - (b k)⁻¹ - (a n - (b n)⁻¹))) +
              ENNReal.ofReal ((3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - ℓ))))) := by
  have hM1 : 1 ≤ M := by linarith
  have hM0 : 0 < M := by linarith
  have hd1 : 1 ≤ d := by omega
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  obtain ⟨Ct, hCt0, hCt⟩ :=
    exists_lintegral_tail_le.{u_1} (d := d) M (M ^ 2) hM1 (sq_nonneg M)
  obtain ⟨Cx, hCx0, hCx⟩ :=
    exists_lintegral_maxTrace_mul_jDefect_le.{u_1} (d := d) M (M ^ 2) hM1 (sq_nonneg M)
  obtain ⟨Cc, hCc0, hCc⟩ := exists_lintegral_maxTrace_mul_jDefect_le_conc.{u_1} (d := d) M
    (M ^ 2) M hM1 (sq_nonneg M) hM0.le
  obtain ⟨Cj, hCj0, hCj⟩ :=
    exists_jDefect_moments.{u_1} (d := d) M (M ^ 2) hM1 (sq_nonneg M)
  set K : ℝ := 4 * M ^ 2 + 4 * M ^ 5 * (1 + d) with hK
  set Cv : ℝ := 2 * (2 * (d * M) ^ 2 + 2 * M ^ 2) with hCv
  set C₂ : ℝ := max (4 * Cc) (4 * M ^ 2 * Cv + 4 * M ^ 6 + 4 * Cx) with hC₂
  set G : ℝ := (1 - (3 : ℝ) ^ (-(1 / 4 : ℝ)))⁻¹ with hG
  have hK0 : 0 ≤ K := by positivity
  have hCv0 : 0 ≤ Cv := by positivity
  have hC₂0 : 0 ≤ C₂ := le_max_of_le_left (by positivity)
  have hG0 : 0 ≤ G := by
    have : (3 : ℝ) ^ (-(1 / 4 : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    rw [hG]
    exact inv_nonneg.2 (by linarith)
  refine ⟨max K (C₂ * G + Ct), le_max_of_le_left hK0, ?_⟩
  intro R hR Ω _ μ _ c hc hcm hlaw a b hab ℓ n hRℓ hℓn p hp
  have hP64 : (64 : ℝ) ≤ momentExp d := le_momentExp d
  have hmom1 : MomentBound μ c M 1 := momentBound_of_isFiniteRangeLaw hcm hlaw (by norm_num)
    (by linarith)
  have hmom2 : MomentBound μ c M 2 := momentBound_of_isFiniteRangeLaw hcm hlaw (by norm_num)
    (by linarith)
  have hmomr : MomentBound μ c M (2 * ((d : ℝ) + 1)) :=
    momentBound_of_isFiniteRangeLaw hcm hlaw (by positivity)
      (mul_add_one_le_momentExp (by norm_num) d)
  have hmom4 : MomentBound μ c M (4 * ((d : ℝ) + 1)) :=
    momentBound_of_isFiniteRangeLaw hcm hlaw (by positivity)
      (mul_add_one_le_momentExp (by norm_num) d)
  obtain ⟨hbound, hant, hantb⟩ :=
      scalar_means_bounds_and_antitone_of_eq_mul_one hd1 hM0 μ c hc hcm hlaw a b hab
  have hbd : ∀ k, |a k| ≤ M ∧ |b k| ≤ M := by
    intro k
    obtain ⟨h1, h2, h3, h4, -⟩ := hbound k
    have hM' : 0 < M⁻¹ := inv_pos.2 hM0
    exact ⟨abs_le.2 ⟨by linarith, h2⟩, abs_le.2 ⟨by linarith, h4⟩⟩
  have hp1 : p ⬝ᵥ p ≤ 1 := hp.le
  have hq : ((b n)⁻¹ • p) ⬝ᵥ ((b n)⁻¹ • p) = (b n)⁻¹ * (b n)⁻¹ := by
    rw [smul_dotProduct, dotProduct_smul, hp, smul_eq_mul, smul_eq_mul, mul_one]
  have hbnM : (b n)⁻¹ ≤ M := by
    obtain ⟨-, -, h3, -⟩ := hbound n
    have hbn0 : 0 < b n := lt_of_lt_of_le (inv_pos.2 hM0) h3
    rw [inv_le_comm₀ hbn0 hM0]
    exact h3
  have hqM : ((b n)⁻¹ • p) ⬝ᵥ ((b n)⁻¹ • p) ≤ M ^ 2 := by
    rw [hq]
    obtain ⟨-, -, h3, -⟩ := hbound n
    have hbn0 : 0 < b n := lt_of_lt_of_le (inv_pos.2 hM0) h3
    have : 0 ≤ (b n)⁻¹ := inv_nonneg.2 hbn0.le
    nlinarith
  have htail := ((hCt μ c hc hcm hmom2 hmomr n p ((b n)⁻¹ • p) hp1 hqM).1).trans
    (ENNReal.ofReal_le_ofReal (div_sqrt_pow_le_mul_rpow n ℓ hCt0))
  have hk : ∀ k ∈ range (n + 1), ENNReal.ofReal (((3 : ℝ) ^ (n - k))⁻¹) *
        (2 * ∫⁻ ω, ENNReal.ofReal (((triadicIndex d (n - k)).card : ℝ)⁻¹ *
            ∑ y ∈ triadicIndex d (n - k),
              (coarseB (c ω) (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc ω e) *ᵥ
                  ((b n)⁻¹ • p) - p) ⬝ᵥ
                (coarseB (c ω) (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc ω e) *ᵥ
                  ((b n)⁻¹ • p) - p)) ∂μ +
          4 * ∫⁻ ω, ENNReal.ofReal (maxTraceB (c ω) (hc ω) n k *
            jDefect (c ω) (hc ω) n k p ((b n)⁻¹ • p)) ∂μ) ≤
      (if ℓ ≤ k then ENNReal.ofReal (K * (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - k)))) *
        (coarseDeviation μ c hc a b k + ENNReal.ofReal (a k - (b k)⁻¹ - (a n - (b n)⁻¹)))
        else 0) +
        ENNReal.ofReal (C₂ * (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - ℓ))) *
          (3 : ℝ) ^ (-((1 / 4 : ℝ) * ((n - k : ℕ) : ℝ)))) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    obtain ⟨hak1, hak2, hbk1, hbk2, hδk1, hδk2⟩ := hbound k
    obtain ⟨han1, han2, hbn1, hbn2, hδn1, hδn2⟩ := hbound n
    have hdev := (lintegral_avg_deviation_le hc hcm hlaw.1 a b (n := n) (k := k) p hp).1
    by_cases hℓk : ℓ ≤ k
    · rw [if_pos hℓk]
      have hmj := (hCc μ c hc hcm hlaw.1 hlaw.2.2.1 hmom2 hmom4 a b hab n k ℓ p
        ((b n)⁻¹ • p) (hbd ℓ) hRℓ hℓk hkn hp1 hqM).1
      obtain ⟨hint, hmean, -⟩ := hCj μ c hc hcm hlaw.1 hmom1 hmom2 a b hab n k p
        ((b n)⁻¹ • p) hkn hp1 hqM
      have hjd : ∫⁻ ω, ENNReal.ofReal (jDefect (c ω) (hc ω) n k p ((b n)⁻¹ • p)) ∂μ ≤
          ENNReal.ofReal (((a k - a n) * 1 + (b k - b n) * ((b n)⁻¹ * (b n)⁻¹)) / 2) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hint
          (Filter.Eventually.of_forall fun ω => jDefect_nonneg (c ω) (hc ω) hkn _ _), hmean,
          hp, hq]
      exact summand_le_target_conc hd hℓk hkn hM1 hCc0 (le_max_left _ _) hbn1 (hantb hkn) hbk2
        (hant hkn) le_rfl hdev hjd hmj
    · rw [if_neg hℓk, zero_add]
      have hkℓ : k < ℓ := not_le.1 hℓk
      have hmj := (hCx μ c hc hcm hmom2 hmom4 n k p ((b n)⁻¹ • p) hkn hp1 hqM).1
      have hv := coarseDeviation_le hc hcm hmom2 (fun k => (hbd k).1) (fun k => (hbd k).2) k
      refine summand_le_target_crude hkℓ hℓn hM1 hCx0 hCv0 (le_max_right _ _) hbn1 (hantb hkn)
        hbk2 (hant hkn) (by linarith) le_rfl hdev hv hmj
  refine (lintegral_gradMajorant_le_sum hc hcm n p ((b n)⁻¹ • p)).trans ?_
  refine (add_le_add (sum_summand_le_target (n := n) (ℓ := ℓ) (C₁ := K) (C₂ := C₂)
    (V := fun k => coarseDeviation μ c hc a b k +
      ENNReal.ofReal (a k - (b k)⁻¹ - (a n - (b n)⁻¹))) hK0 hC₂0 hk) htail).trans ?_
  have hw : (0 : ℝ) ≤ (3 : ℝ) ^ (-((1 / 2 : ℝ) * ((n : ℝ) - ℓ))) := Real.rpow_nonneg (by norm_num) _
  rw [add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity), mul_add]
  refine add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) le_rfl) ?_
  rw [← ENNReal.ofReal_mul (le_max_of_le_left hK0)]
  refine ENNReal.ofReal_le_ofReal ?_
  have := le_max_right K (C₂ * G + Ct)
  nlinarith

end LatticeHC

end
