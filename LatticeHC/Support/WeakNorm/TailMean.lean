import LatticeHC.Support.AppendixA.CoarseComparison
import LatticeHC.Support.AppendixA.CoarseMomentsLq
import LatticeHC.Support.WeakNorm.CutoffChildrenAvg
import LatticeHC.Support.WeakNorm.MajorantMeasurable
import LatticeHC.Support.WeakNorm.ScaleMajorant

/-!
# The unit-scale tail of the majorants

For a law with moments of orders `2` and `2(d + 1)`, `|p|² ≤ 1` and `|q|² ≤ Q`, the
expectations of `3^{−n} max_e c_e^{∓1} · 2J_{□_n}` are at most `C(d, M, Q) 3^{−n/2}`: Hölder,
Jensen, the union bound over the `≤ d 2^d 3^{nd}` edges of `□_n`, and the second moments of the
coarse matrices.
-/

open LatticeProb Matrix Finset MeasureTheory
open scoped Matrix.Norms.L2Operator ENNReal NNReal

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- **Jensen's inequality for powers** on a probability space: for a nonnegative measurable `f`
and `0 < a ≤ b`, `E f^a ≤ (E f^b)^{a/b}`. -/
theorem lintegral_ofReal_rpow_le_rpow_lintegral_ofReal_rpow {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    (hf0 : ∀ ω, 0 ≤ f ω) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫⁻ ω, ENNReal.ofReal (f ω) ^ a ∂μ ≤
      (∫⁻ ω, ENNReal.ofReal (f ω) ^ b ∂μ) ^ (a / b) := by
  have h := eLpNorm'_le_eLpNorm'_of_exponent_le ha hab μ hf.aestronglyMeasurable
  unfold eLpNorm' at h
  simp only [Real.enorm_eq_ofReal (hf0 _)] at h
  have h2 := ENNReal.rpow_le_rpow h ha.le
  rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ ha.ne',
    ENNReal.rpow_one] at h2
  rwa [show a / b = 1 / b * a by ring]

/-- **Hölder with Jensen**: for `r ≥ 2`, `E[f g] ≤ (E f^r)^{1/r} (E g²)^{1/2}` on a probability
space (Hölder with exponents `2, 2` and then `L²` below `L^r`). -/
theorem lintegral_ofReal_mul_le_rpow_mul_rpow {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    (hf0 : ∀ ω, 0 ≤ f ω) {g : Ω → ℝ≥0∞} (hg : Measurable g) {r : ℝ} (hr : 2 ≤ r) :
    ∫⁻ ω, ENNReal.ofReal (f ω) * g ω ∂μ ≤
      (∫⁻ ω, ENNReal.ofReal (f ω) ^ r ∂μ) ^ (1 / r) *
        (∫⁻ ω, g ω ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := by
  have hpq : (2 : ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
  have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq
    (f := fun ω => ENNReal.ofReal (f ω)) (g := g)
    (ENNReal.measurable_ofReal.comp hf).aemeasurable hg.aemeasurable
  have h2 := lintegral_ofReal_rpow_le_rpow_lintegral_ofReal_rpow (μ := μ) hf hf0 (a := 2) (b := r)
    (by norm_num) hr
  refine h1.trans ?_
  gcongr ?_ * _
  calc (∫⁻ ω, ENNReal.ofReal (f ω) ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))
      ≤ ((∫⁻ ω, ENNReal.ofReal (f ω) ^ r ∂μ) ^ (2 / r)) ^ (1 / (2 : ℝ)) :=
        ENNReal.rpow_le_rpow h2 (by norm_num)
    _ = _ := by
        rw [← ENNReal.rpow_mul]
        congr 1
        field_simp

/-- The `r`-th power of a finite supremum of nonnegative terms is at most the sum of the powers. -/
theorem ofReal_sup_toNNReal_rpow_le_sum {ι : Type*} (s : Finset ι) (h : ι → ℝ) {r : ℝ}
    (hr : 0 < r) :
    ENNReal.ofReal ((s.sup fun e => (h e).toNNReal : ℝ≥0) : ℝ) ^ r ≤
      ∑ e ∈ s, ENNReal.ofReal (h e) ^ r := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [ENNReal.zero_rpow_of_pos hr]
  obtain ⟨e, he, heq⟩ := Finset.exists_mem_eq_sup s hs fun e => (h e).toNNReal
  rw [heq, ENNReal.ofReal_coe_nnreal]
  exact Finset.single_le_sum (f := fun e => ENNReal.ofReal (h e) ^ r) (fun _ _ => zero_le) he

/-- **Union bound** for the `r`-th moment of a finite supremum: if `E ofReal(h_e)^r ≤ K` for each
of the `|s|` indices, then `E (sup_e h_e)^r ≤ |s| K`. -/
theorem lintegral_ofReal_sup_toNNReal_rpow_le {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {h : Ω → ι → ℝ} (hm : ∀ e, Measurable fun ω => h ω e) {r : ℝ} (hr : 0 < r)
    {K : ℝ≥0∞} (hK : ∀ e, ∫⁻ ω, ENNReal.ofReal (h ω e) ^ r ∂μ ≤ K) :
    ∫⁻ ω, ENNReal.ofReal ((s.sup fun e => (h ω e).toNNReal : ℝ≥0) : ℝ) ^ r ∂μ ≤ s.card * K := by
  calc ∫⁻ ω, ENNReal.ofReal ((s.sup fun e => (h ω e).toNNReal : ℝ≥0) : ℝ) ^ r ∂μ
      ≤ ∫⁻ ω, ∑ e ∈ s, ENNReal.ofReal (h ω e) ^ r ∂μ :=
        lintegral_mono fun ω => ofReal_sup_toNNReal_rpow_le_sum s (h ω) hr
    _ = ∑ e ∈ s, ∫⁻ ω, ENNReal.ofReal (h ω e) ^ r ∂μ :=
        lintegral_finsetSum _ fun e _ => (ENNReal.measurable_ofReal.comp (hm e)).pow_const r
    _ ≤ ∑ e ∈ s, K := Finset.sum_le_sum fun e _ => hK e
    _ = s.card * K := by rw [Finset.sum_const, nsmul_eq_mul]

/-- **Pointwise bound of the `J` value** by the operator norms of the coarse matrices:
`2J(□, p, q) ≤ ‖A_□‖ + Q ‖B_□‖ + (1 + Q)` for `|p|² ≤ 1` and `|q|² ≤ Q`. -/
theorem two_mul_jValue_le_norm_add (c : Edge d → ℝ) (z : Site d) (L : ℕ)
    (hc : ∀ e ∈ edgesOf z L, 0 < c e) (p q : Fin d → ℝ) {Q : ℝ} (hp : p ⬝ᵥ p ≤ 1)
    (hq : q ⬝ᵥ q ≤ Q) :
    2 * jValue c z L hc p q ≤
      ‖coarseA c z L hc‖ + Q * ‖coarseB c z L hc‖ + (1 + Q) := by
  have hA := (le_abs_self _).trans (abs_dotProduct_mulVec_le_opNorm (coarseA c z L hc) p)
  have hB := (le_abs_self _).trans (abs_dotProduct_mulVec_le_opNorm (coarseB c z L hc) q)
  have hAn := norm_nonneg (coarseA c z L hc)
  have hBn := norm_nonneg (coarseB c z L hc)
  have h0 : 0 ≤ (p + q) ⬝ᵥ (p + q) := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  simp only [add_dotProduct, dotProduct_add] at h0
  rw [dotProduct_comm q p] at h0
  unfold jValue
  nlinarith [mul_le_mul_of_nonneg_left hp hAn, mul_le_mul_of_nonneg_left hq hBn]

/-- Taking the square root undoes squaring in `ℝ≥0∞`. -/
theorem rpow_two_rpow_one_div_two (x : ℝ≥0∞) : (x ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = x := by
  rw [← ENNReal.rpow_mul]
  norm_num

/-- **Minkowski bound for the majorant of `2J`**: if `E F² ≤ a²` and `E G² ≤ b²` for nonnegative
`F, G`, then `‖F + Q G + t‖_{L²} ≤ a + Q b + t` for constants `Q, t ≥ 0`. -/
theorem lintegral_sq_ofReal_add_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {F G : Ω → ℝ} (hF : Measurable F) (hG : Measurable G)
    (hF0 : ∀ ω, 0 ≤ F ω) (hG0 : ∀ ω, 0 ≤ G ω) {a b Q t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hQ : 0 ≤ Q) (ht : 0 ≤ t)
    (hFa : ∫⁻ ω, ENNReal.ofReal (F ω) ^ (2 : ℝ) ∂μ ≤ ENNReal.ofReal a ^ (2 : ℝ))
    (hGb : ∫⁻ ω, ENNReal.ofReal (G ω) ^ (2 : ℝ) ∂μ ≤ ENNReal.ofReal b ^ (2 : ℝ)) :
    (∫⁻ ω, ENNReal.ofReal (F ω + Q * G ω + t) ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) ≤
      ENNReal.ofReal (a + Q * b + t) := by
  have hFm : Measurable fun ω => ENNReal.ofReal (F ω) := ENNReal.measurable_ofReal.comp hF
  have hGm : Measurable fun ω => ENNReal.ofReal Q * ENNReal.ofReal (G ω) :=
    (ENNReal.measurable_ofReal.comp hG).const_mul _
  have hsplit : ∀ ω, ENNReal.ofReal (F ω + Q * G ω + t) =
      ENNReal.ofReal (F ω) + ENNReal.ofReal Q * ENNReal.ofReal (G ω) + ENNReal.ofReal t :=
    fun ω => by
    rw [ENNReal.ofReal_add (add_nonneg (hF0 ω) (mul_nonneg hQ (hG0 ω))) ht,
      ENNReal.ofReal_add (hF0 ω) (mul_nonneg hQ (hG0 ω)), ENNReal.ofReal_mul hQ]
  simp only [hsplit]
  have h1 := ENNReal.lintegral_Lp_add_le (μ := μ) (p := 2)
    (f := fun ω => ENNReal.ofReal (F ω) + ENNReal.ofReal Q * ENNReal.ofReal (G ω))
    (g := fun _ => ENNReal.ofReal t) (hFm.add hGm).aemeasurable measurable_const.aemeasurable
    (by norm_num)
  have h2 := ENNReal.lintegral_Lp_add_le (μ := μ) (p := 2)
    (f := fun ω => ENNReal.ofReal (F ω)) (g := fun ω => ENNReal.ofReal Q * ENNReal.ofReal (G ω))
    hFm.aemeasurable hGm.aemeasurable (by norm_num)
  have e1 : (∫⁻ ω, ENNReal.ofReal (F ω) ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) ≤ ENNReal.ofReal a := by
    calc _ ≤ (ENNReal.ofReal a ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := ENNReal.rpow_le_rpow hFa (by norm_num)
      _ = _ := rpow_two_rpow_one_div_two _
  have e2 : (∫⁻ ω, (ENNReal.ofReal Q * ENNReal.ofReal (G ω)) ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) ≤
      ENNReal.ofReal Q * ENNReal.ofReal b := by
    have hq2 : ∀ ω, (ENNReal.ofReal Q * ENNReal.ofReal (G ω)) ^ (2 : ℝ) =
        ENNReal.ofReal Q ^ (2 : ℝ) * ENNReal.ofReal (G ω) ^ (2 : ℝ) := fun ω =>
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
    simp only [hq2]
    have hGm2 : Measurable fun ω => ENNReal.ofReal (G ω) ^ (2 : ℝ) :=
      (ENNReal.measurable_ofReal.comp hG).pow_const _
    rw [lintegral_const_mul _ hGm2]
    calc _ ≤ (ENNReal.ofReal Q ^ (2 : ℝ) * ENNReal.ofReal b ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
          ENNReal.rpow_le_rpow (by gcongr) (by norm_num)
      _ = _ := by
          rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), rpow_two_rpow_one_div_two]
  have e3 : (∫⁻ _ : Ω, ENNReal.ofReal t ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) = ENNReal.ofReal t := by
    rw [lintegral_const, measure_univ, mul_one, rpow_two_rpow_one_div_two]
  rw [ENNReal.ofReal_add (add_nonneg ha (mul_nonneg hQ hb)) ht,
    ENNReal.ofReal_add ha (mul_nonneg hQ hb), ENNReal.ofReal_mul hQ]
  refine h1.trans ?_
  rw [e3]
  gcongr
  exact h2.trans (add_le_add e1 e2)
/-- The square of `√3^n` is `3^n`. -/
theorem sq_sqrt_three_pow (n : ℕ) : (Real.sqrt 3 ^ n) ^ 2 = (3 : ℝ) ^ n := by
  rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]

/-- **The numeric bound on the number of edges of `□_n`**: at most `d 2^d (√3^n)^{2(d+1)}`. -/
theorem card_edgesOf_le_mul_rpow (n : ℕ) :
    ((edgesOf (0 : Site d) (3 ^ n)).card : ℝ) ≤
      d * 2 ^ d * (Real.sqrt 3 ^ n) ^ (2 * ((d : ℝ) + 1)) := by
  have h1 : (edgesOf (0 : Site d) (3 ^ n)).card ≤ d * (3 ^ n + 1) ^ d := card_edgesOf_le _ _
  have h2 : ((edgesOf (0 : Site d) (3 ^ n)).card : ℝ) ≤ d * ((3 : ℝ) ^ n + 1) ^ d := by
    exact_mod_cast h1
  have hs : (Real.sqrt 3 ^ n) ^ (2 * ((d : ℝ) + 1)) = ((3 : ℝ) ^ n) ^ (d + 1) := by
    rw [show 2 * ((d : ℝ) + 1) = ((2 * (d + 1) : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
      pow_mul, sq_sqrt_three_pow]
  have h3 : (1 : ℝ) ≤ 3 ^ n := one_le_pow₀ (by norm_num)
  have h4 : ((3 : ℝ) ^ n + 1) ^ d ≤ 2 ^ d * ((3 : ℝ) ^ n) ^ (d + 1) := by
    calc ((3 : ℝ) ^ n + 1) ^ d ≤ (2 * (3 : ℝ) ^ n) ^ d :=
          pow_le_pow_left₀ (by positivity) (by linarith) d
      _ = 2 ^ d * ((3 : ℝ) ^ n) ^ d := mul_pow _ _ _
      _ ≤ 2 ^ d * ((3 : ℝ) ^ n) ^ (d + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h3 (Nat.le_succ d)) (by positivity)
  rw [hs]
  calc _ ≤ _ := h2
    _ ≤ d * (2 ^ d * ((3 : ℝ) ^ n) ^ (d + 1)) := by gcongr
    _ = _ := by ring
/-- **The `L^{2(d+1)}` norm of the supremum**: `(|edges| M^{2(d+1)})^{1/(2(d+1))}` is at most
`(d 2^d)^{1/(2(d+1))} M √3^n`. -/
theorem card_mul_rpow_rpow_le (n : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    ((edgesOf (0 : Site d) (3 ^ n)).card * ENNReal.ofReal M ^ (2 * ((d : ℝ) + 1))) ^
        (1 / (2 * ((d : ℝ) + 1))) ≤
      ENNReal.ofReal (((d : ℝ) * 2 ^ d) ^ (1 / (2 * ((d : ℝ) + 1))) * M * Real.sqrt 3 ^ n) := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hr0 : 0 < 2 * ((d : ℝ) + 1) := by positivity
  have hs0 : 0 ≤ Real.sqrt 3 ^ n := by positivity
  have hcard := card_edgesOf_le_mul_rpow (d := d) n
  rw [ENNReal.ofReal_rpow_of_nonneg hM hr0.le, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ((edgesOf (0 : Site d) (3 ^ n)).card * M ^ (2 * ((d : ℝ) + 1))) ^ (1 / (2 * ((d : ℝ) + 1)))
      ≤ (((d : ℝ) * 2 ^ d) * (Real.sqrt 3 ^ n * M) ^ (2 * ((d : ℝ) + 1))) ^
          (1 / (2 * ((d : ℝ) + 1))) := by
        refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
        rw [Real.mul_rpow hs0 hM, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = ((d : ℝ) * 2 ^ d) ^ (1 / (2 * ((d : ℝ) + 1))) * Real.sqrt 3 ^ n * M := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
          mul_one_div_cancel hr0.ne', Real.rpow_one]
        ring
    _ = _ := by ring
/-- **The unit-scale tail for one supremum**: if `h_e` have `E ofReal(h_e)^{2(d+1)} ≤ M^{2(d+1)}`
and `c` has second moments `M`, then `E[3^{−n} sup_e h_e · 2J_{□_n}] ≤ C/√3^n`. -/
theorem lintegral_sup_mul_jValue_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {M Q : ℝ} (hM : 1 ≤ M) (hQ : 0 ≤ Q) {c : Ω → Edge d → ℝ}
    (hc : ∀ ω e, 0 < c ω e) (hcm : ∀ e, Measurable fun ω => c ω e) (hmom : MomentBound μ c M 2)
    {h : Ω → Edge d → ℝ} (hhm : ∀ e, Measurable fun ω => h ω e)
    (hhmom : ∀ e, ∫⁻ ω, ENNReal.ofReal (h ω e) ^ (2 * ((d : ℝ) + 1)) ∂μ ≤
      ENNReal.ofReal M ^ (2 * ((d : ℝ) + 1)))
    (n : ℕ) (p q : Fin d → ℝ) (hp : p ⬝ᵥ p ≤ 1) (hq : q ⬝ᵥ q ≤ Q) :
    ∫⁻ ω, ENNReal.ofReal
        (((edgesOf (0 : Site d) (3 ^ n)).sup fun e => (h ω e).toNNReal : NNReal) *
          (2 * jValue (c ω) 0 (3 ^ n) (fun e _ => hc ω e) p q) / (3 : ℝ) ^ n) ∂μ ≤
      ENNReal.ofReal (((d : ℝ) * 2 ^ d) ^ (1 / (2 * ((d : ℝ) + 1))) * M *
        (d * M + Q * (d * M) + (1 + Q)) / Real.sqrt 3 ^ n) := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hM0 : 0 ≤ M := by linarith
  have hr2 : (2 : ℝ) ≤ 2 * ((d : ℝ) + 1) := by linarith
  have hL : 1 ≤ 3 ^ n := Nat.one_le_pow _ _ (by norm_num)
  have hs : 0 < Real.sqrt 3 ^ n := by positivity
  obtain ⟨hAm, hBm⟩ := measurable_norm_coarse hc hcm (0 : Site d) (3 ^ n)
  have hX : Measurable fun ω =>
      (((edgesOf (0 : Site d) (3 ^ n)).sup fun e => (h ω e).toNNReal : NNReal) : ℝ) :=
    Measurable.coe_nnreal_real (measurable_finset_sup_nnreal _ fun e _ => (hhm e).real_toNNReal)
  have hX0 : ∀ ω,
      0 ≤ (((edgesOf (0 : Site d) (3 ^ n)).sup fun e => (h ω e).toNNReal : NNReal) : ℝ) :=
    fun ω => NNReal.coe_nonneg _
  have hYm : Measurable fun ω => ‖coarseA (c ω) 0 (3 ^ n) (fun e _ => hc ω e)‖ +
      Q * ‖coarseB (c ω) 0 (3 ^ n) (fun e _ => hc ω e)‖ + (1 + Q) :=
    (hAm.add (hBm.const_mul Q)).add measurable_const
  have hY0 : ∀ ω, 0 ≤ ‖coarseA (c ω) 0 (3 ^ n) (fun e _ => hc ω e)‖ +
      Q * ‖coarseB (c ω) 0 (3 ^ n) (fun e _ => hc ω e)‖ + (1 + Q) := fun ω => by positivity
  -- (a) the pointwise bound of `2 J` and the factorization of the factor `3^{-n}`
  have hpt : ∀ ω, ENNReal.ofReal
      (((edgesOf (0 : Site d) (3 ^ n)).sup fun e => (h ω e).toNNReal : NNReal) *
        (2 * jValue (c ω) 0 (3 ^ n) (fun e _ => hc ω e) p q) / (3 : ℝ) ^ n) ≤
      (ENNReal.ofReal
          (((edgesOf (0 : Site d) (3 ^ n)).sup fun e => (h ω e).toNNReal : NNReal) : ℝ) *
        ENNReal.ofReal (‖coarseA (c ω) 0 (3 ^ n) (fun e _ => hc ω e)‖ +
          Q * ‖coarseB (c ω) 0 (3 ^ n) (fun e _ => hc ω e)‖ + (1 + Q))) *
        ENNReal.ofReal (((3 : ℝ) ^ n)⁻¹) := fun ω => by
    rw [← ENNReal.ofReal_mul (hX0 ω), ← ENNReal.ofReal_mul (mul_nonneg (hX0 ω) (hY0 ω)),
      div_eq_mul_inv]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ?_ (hX0 ω)) (by positivity))
    exact two_mul_jValue_le_norm_add _ _ _ _ p q hp hq
  -- (c) Hölder, (b) the union bound, and the second moment of the majorant of `2 J`
  have hhol := lintegral_ofReal_mul_le_rpow_mul_rpow (μ := μ) hX hX0
    (g := fun ω => ENNReal.ofReal (‖coarseA (c ω) 0 (3 ^ n) (fun e _ => hc ω e)‖ +
      Q * ‖coarseB (c ω) 0 (3 ^ n) (fun e _ => hc ω e)‖ + (1 + Q)))
    (ENNReal.measurable_ofReal.comp hYm) hr2
  have hunion := lintegral_ofReal_sup_toNNReal_rpow_le (μ := μ) (edgesOf (0 : Site d) (3 ^ n)) hhm
    (by positivity : (0 : ℝ) < 2 * ((d : ℝ) + 1)) hhmom
  have hL2 := lintegral_sq_ofReal_add_le (μ := μ) hAm hBm (fun ω => norm_nonneg _)
    (fun ω => norm_nonneg _) (a := d * M) (b := d * M) (by positivity) (by positivity) hQ
    (t := 1 + Q) (by linarith) (lintegral_norm_coarse_pow_le hc hcm hmom (by norm_num) 0 hL).1
    (lintegral_norm_coarse_pow_le hc hcm hmom (by norm_num) 0 hL).2
  have hnorm := card_mul_rpow_rpow_le (d := d) n hM0
  have step1 := (lintegral_mono hpt).trans
    (le_of_eq (lintegral_mul_const' (μ := μ) (ENNReal.ofReal (((3 : ℝ) ^ n)⁻¹))
      (fun ω => ENNReal.ofReal
        (((edgesOf (0 : Site d) (3 ^ n)).sup fun e => (h ω e).toNNReal : NNReal) : ℝ) *
        ENNReal.ofReal (‖coarseA (c ω) 0 (3 ^ n) (fun e _ => hc ω e)‖ +
          Q * ‖coarseB (c ω) 0 (3 ^ n) (fun e _ => hc ω e)‖ + (1 + Q)))
      ENNReal.ofReal_ne_top))
  have step2 := hhol.trans (mul_le_mul'
    ((ENNReal.rpow_le_rpow hunion (by positivity)).trans hnorm) hL2)
  refine step1.trans ((mul_le_mul' step2 le_rfl).trans (le_of_eq ?_))
  have hC2 : 0 ≤ (d : ℝ) * M + Q * (d * M) + (1 + Q) := by positivity
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [← sq_sqrt_three_pow n]
  field_simp
/-- **The unit-scale tail of the majorants**: for a law with moments of order `2` and `2(d + 1)`,
`|p|² ≤ 1` and `|q|² ≤ Q`, the expectations of
`3^{−n} max_e c_e^{∓1} · 2J_{□_n}` are at most `C(d, M, Q) 3^{−n/2}`: Hölder, the union bound
`E max_e c_e^{∓2(d+1)} ≤ |edges| M^{2(d+1)}` over the `≤ d 2^d 3^{nd}` edges of `□_n`, and the
second moments of the coarse matrices. -/
theorem exists_lintegral_tail_le (M Q : ℝ) (hM : 1 ≤ M) (hQ : 0 ≤ Q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (c : Ω → Edge d → ℝ) (hc : ∀ ω e, 0 < c ω e), (∀ e, Measurable fun ω => c ω e) →
      MomentBound μ c M 2 → MomentBound μ c M (2 * ((d : ℝ) + 1)) →
      ∀ (n : ℕ) (p q : Fin d → ℝ), p ⬝ᵥ p ≤ 1 → q ⬝ᵥ q ≤ Q →
      ∫⁻ ω, ENNReal.ofReal
          (((edgesOf (0 : Site d) (3 ^ n)).sup fun e => (c ω e)⁻¹.toNNReal : NNReal) *
            (2 * jValue (c ω) 0 (3 ^ n) (fun e _ => hc ω e) p q) / (3 : ℝ) ^ n) ∂μ ≤
          ENNReal.ofReal (C / Real.sqrt 3 ^ n) ∧
        ∫⁻ ω, ENNReal.ofReal
          (((edgesOf (0 : Site d) (3 ^ n)).sup fun e => (c ω e).toNNReal : NNReal) *
            (2 * jValue (c ω) 0 (3 ^ n) (fun e _ => hc ω e) p q) / (3 : ℝ) ^ n) ∂μ ≤
          ENNReal.ofReal (C / Real.sqrt 3 ^ n) := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hM0 : 0 ≤ M := by linarith
  refine ⟨((d : ℝ) * 2 ^ d) ^ (1 / (2 * ((d : ℝ) + 1))) * M *
    (d * M + Q * (d * M) + (1 + Q)), by positivity, ?_⟩
  intro Ω _ μ _ c hc hcm hmom2 hmomr n p q hp hq
  constructor
  · refine lintegral_sup_mul_jValue_le μ hM hQ hc hcm hmom2 (h := fun ω e => (c ω e)⁻¹)
      (fun e => (hcm e).inv) (fun e => ?_) n p q hp hq
    refine le_of_eq_of_le (lintegral_congr fun ω => ?_) (hmomr e).2
    rw [ENNReal.ofReal_inv_of_pos (hc ω e), ENNReal.inv_rpow, ENNReal.rpow_neg]
  · exact lintegral_sup_mul_jValue_le μ hM hQ hc hcm hmom2 (h := c) hcm
      (fun e => (hmomr e).1) n p q hp hq

end LatticeHC

end
