import LatticeHC.Support.WeakNorm.JValueMean
import LatticeHC.Support.WeakNorm.ScaleMajorant
import LatticeHC.Support.WeakNorm.TailMean

/-!
# The additivity defect

The additivity defect `avg_{Q∈P_k(□_n)} J_Q − J_{□_n} = ½ avg_Q ℰ_Q(φ_Q − φ)` is nonnegative; for a
stationary law with moment bound and scalar means it is integrable with mean `((a_k − a_n)|p|² +
(b_k − b_n)|q|²)/2` and its second moment is bounded by `C(d, M, Q)`.
-/

open LatticeProb Matrix Finset MeasureTheory

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- **The value `J(□, p, q)` of a cube is nonnegative**: `2 J = ℰ_□(u_N − u_D) ≥ 0` for the
optimizer pair. -/
theorem jValue_nonneg_of_pos (c : Edge d → ℝ) (z : Site d) {L : ℕ} (hL : 1 ≤ L)
    (hc : ∀ e ∈ edgesOf z L, 0 < c e) (p q : Fin d → ℝ) : 0 ≤ jValue c z L hc p q := by
  obtain ⟨uN, uD, h⟩ := exists_isOptimizerPair c z L hc p q
  have h1 := h.cubeEnergy_eq hL
  have h0 := cubeEnergy_nonneg c z L hc (fun y => uN y - uD y)
  linarith

/-- **Jensen's inequality for a finite average**: `(avg f)² ≤ avg f²`. -/
theorem sq_avg_le_avg_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((s.card : ℝ)⁻¹ * ∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ)⁻¹ * ∑ i ∈ s, f i ^ 2 := by
  simpa [div_eq_inv_mul, mul_comm] using sum_div_card_sq_le_sum_sq_div_card (s := s) (f := f)

/-- **The additivity defect is at most the average of the `J` values of the children**, since
`J_□ ≥ 0`. -/
theorem jDefect_le_avg_jValue (c : Edge d → ℝ) (hc : ∀ e, 0 < c e) (n k : ℕ) (p q : Fin d → ℝ) :
    jDefect c hc n k p q ≤ ((triadicIndex d (n - k)).card : ℝ)⁻¹ *
      ∑ y ∈ triadicIndex d (n - k),
        jValue c (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc e) p q := by
  have h := jValue_nonneg_of_pos c 0 (Nat.one_le_pow n 3 (by norm_num)) (fun e _ => hc e) p q
  unfold jDefect
  linarith

/-- **The additivity defect is nonnegative**: `avg_{Q ∈ P_k(□_n)} J_Q − J_{□_n} = ½ avg_Q ℰ_Q(φ_Q −
φ) ≥ 0`. -/
theorem jDefect_nonneg (c : Edge d → ℝ) (hc : ∀ e, 0 < c e) {n k : ℕ} (hkn : k ≤ n)
    (p q : Fin d → ℝ) : 0 ≤ jDefect c hc n k p q := by
  classical
  have hm : 1 ≤ 3 ^ k := Nat.one_le_pow _ _ (by norm_num)
  have hN : 1 ≤ 3 ^ (n - k) := Nat.one_le_pow _ _ (by norm_num)
  have hmN : 3 ^ k * 3 ^ (n - k) = 3 ^ n := by rw [← pow_add, Nat.add_sub_cancel' hkn]
  obtain ⟨uN, uD, huv⟩ := exists_isOptimizerPair c 0 (3 ^ n) (fun e _ => hc e) p q
  choose uNc uDc huvc using fun y : Fin d → ℕ =>
    exists_isOptimizerPair c (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc e) p q
  have hcard : ((triadicIndex d (n - k)).card : ℝ)⁻¹ = (((3 ^ (n - k) : ℕ) : ℝ) ^ d)⁻¹ := by
    rw [card_triadicIndex_eq_pow, Nat.cast_pow]
  have hE : ((triadicIndex d (n - k)).card : ℝ)⁻¹ * ∑ y ∈ triadicIndex d (n - k),
        cubeEnergy c (triadicCorner 0 k y) (3 ^ k)
          (fun x => (uNc y x - uDc y x) - (uN x - uD x)) =
      2 * jDefect c hc n k p q := by
    unfold jDefect
    rw [hcard]
    exact avg_cubeEnergy_sub_optimizer_eq c hc 0 (3 ^ k) (3 ^ (n - k)) (3 ^ n) hmN hm hN
      p q uN uD huv uNc uDc huvc
  have h0 : 0 ≤ ((triadicIndex d (n - k)).card : ℝ)⁻¹ * ∑ y ∈ triadicIndex d (n - k),
        cubeEnergy c (triadicCorner 0 k y) (3 ^ k)
          (fun x => (uNc y x - uDc y x) - (uN x - uD x)) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ =>
      cubeEnergy_nonneg c _ _ (fun e _ => hc e) _)
  linarith

section Majorant

open scoped Matrix.Norms.L2Operator

/-- **Pointwise bound of the squared additivity defect** by the average over the children of the
squared majorants of `2J`: for `|p|² ≤ 1`, `|q|² ≤ Q`,
`jDefect² ≤ avg_Q (‖A_Q‖ + Q‖B_Q‖ + (1 + Q))²`. -/
theorem jDefect_sq_le_avg_sq_norm_add (c : Edge d → ℝ) (hc : ∀ e, 0 < c e) {n k : ℕ}
    (hkn : k ≤ n) (p q : Fin d → ℝ) {Q : ℝ} (hQ : 0 ≤ Q) (hp : p ⬝ᵥ p ≤ 1) (hq : q ⬝ᵥ q ≤ Q) :
    jDefect c hc n k p q ^ 2 ≤ ((triadicIndex d (n - k)).card : ℝ)⁻¹ *
      ∑ y ∈ triadicIndex d (n - k),
        (‖coarseA c (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc e)‖ +
          Q * ‖coarseB c (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc e)‖ + (1 + Q)) ^ 2 := by
  have hK : 0 ≤ ((triadicIndex d (n - k)).card : ℝ)⁻¹ := by positivity
  have hpt : ∀ y ∈ triadicIndex d (n - k),
      jValue c (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc e) p q ≤
        ‖coarseA c (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc e)‖ +
          Q * ‖coarseB c (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc e)‖ + (1 + Q) :=
    fun y _ => by
    have h1 := two_mul_jValue_le_norm_add c (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc e)
      p q hp hq
    have h2 : 0 ≤ ‖coarseA c (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc e)‖ +
        Q * ‖coarseB c (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc e)‖ + (1 + Q) := by positivity
    linarith
  have hle := (jDefect_le_avg_jValue c hc n k p q).trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) hK)
  have h0 := jDefect_nonneg c hc hkn p q
  exact (pow_le_pow_left₀ h0 hle 2).trans (sq_avg_le_avg_sq _ _)

/-- **The second moment of the majorant of `2J`** on a translated cube of side `L`: if `c` has
moment bound `M` of order `2`, then `E (‖A_□‖ + Q‖B_□‖ + (1 + Q))² ≤ (dM + Q dM + (1 + Q))²`. -/
theorem lintegral_sq_norm_add_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M Q : ℝ} (hM : 1 ≤ M) (hQ : 0 ≤ Q) {c : Ω → Edge d → ℝ}
    (hc : ∀ ω e, 0 < c ω e) (hcm : ∀ e, Measurable fun ω => c ω e)
    (hmom : MomentBound μ c M 2) (z : Site d) {L : ℕ} (hL : 1 ≤ L) :
    ∫⁻ ω, ENNReal.ofReal (‖coarseA (c ω) z L (fun e _ => hc ω e)‖ +
        Q * ‖coarseB (c ω) z L (fun e _ => hc ω e)‖ + (1 + Q)) ^ 2 ∂μ ≤
      ENNReal.ofReal ((d * M + Q * (d * M) + (1 + Q)) ^ 2) := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hM0 : 0 ≤ M := by linarith
  obtain ⟨hAm, hBm⟩ := measurable_norm_coarse hc hcm z L
  have hL2 := lintegral_sq_ofReal_add_le (μ := μ) hAm hBm (fun ω => norm_nonneg _)
    (fun ω => norm_nonneg _) (a := d * M) (b := d * M) (by positivity) (by positivity) hQ
    (t := 1 + Q) (by linarith) (lintegral_norm_coarse_pow_le hc hcm hmom (by norm_num) z hL).1
    (lintegral_norm_coarse_pow_le hc hcm hmom (by norm_num) z hL).2
  have h2 := ENNReal.rpow_le_rpow hL2 (by norm_num : (0 : ℝ) ≤ 2)
  rw [← ENNReal.rpow_mul] at h2
  norm_num at h2
  simpa [ENNReal.rpow_two, ENNReal.ofReal_pow (by positivity : 0 ≤ d * M + Q * (d * M) + (1 + Q))]
    using h2

/-- **The second moment of the additivity defect is bounded**: if `c` has moment bound `M` of
order `2`, `|p|² ≤ 1` and `|q|² ≤ Q`, then `E jDefect² ≤ (dM + Q dM + (1 + Q))²`
(`0 ≤ jDefect ≤ avg_Q J_Q`, Jensen, and the second moments of the majorants of `2 J_Q`). -/
theorem lintegral_sq_jDefect_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M Q : ℝ} (hM : 1 ≤ M) (hQ : 0 ≤ Q) {c : Ω → Edge d → ℝ}
    (hc : ∀ ω e, 0 < c ω e) (hcm : ∀ e, Measurable fun ω => c ω e)
    (hmom : MomentBound μ c M 2) {n k : ℕ} (hkn : k ≤ n) (p q : Fin d → ℝ) (hp : p ⬝ᵥ p ≤ 1)
    (hq : q ⬝ᵥ q ≤ Q) :
    ∫⁻ ω, ENNReal.ofReal (jDefect (c ω) (hc ω) n k p q) ^ 2 ∂μ ≤
      ENNReal.ofReal ((d * M + Q * (d * M) + (1 + Q)) ^ 2) := by
  classical
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hM0 : 0 ≤ M := by linarith
  have hcard : ((triadicIndex d (n - k)).card : ℝ) ≠ 0 := by
    rw [card_triadicIndex_eq_pow]
    positivity
  have hK0 : 0 ≤ ((triadicIndex d (n - k)).card : ℝ)⁻¹ := by positivity
  have hGm : ∀ y ∈ triadicIndex d (n - k), Measurable fun ω =>
      ENNReal.ofReal (‖coarseA (c ω) (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc ω e)‖ +
        Q * ‖coarseB (c ω) (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc ω e)‖ + (1 + Q)) ^ 2 :=
    fun y _ => by
    obtain ⟨hAm, hBm⟩ := measurable_norm_coarse hc hcm (triadicCorner 0 k y) (3 ^ k)
    exact (ENNReal.measurable_ofReal.comp
      ((hAm.add (hBm.const_mul Q)).add measurable_const)).pow_const 2
  have hpt : ∀ ω, ENNReal.ofReal (jDefect (c ω) (hc ω) n k p q) ^ 2 ≤
      ENNReal.ofReal (((triadicIndex d (n - k)).card : ℝ)⁻¹) *
        ∑ y ∈ triadicIndex d (n - k), ENNReal.ofReal
          (‖coarseA (c ω) (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc ω e)‖ +
            Q * ‖coarseB (c ω) (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc ω e)‖ +
              (1 + Q)) ^ 2 := fun ω => by
    have h0 := jDefect_nonneg (c ω) (hc ω) hkn p q
    have h1 := jDefect_sq_le_avg_sq_norm_add (c ω) (hc ω) hkn p q hQ hp hq
    rw [← ENNReal.ofReal_pow h0]
    refine (ENNReal.ofReal_le_ofReal h1).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul hK0, ENNReal.ofReal_sum_of_nonneg fun y _ => by positivity]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    exact ENNReal.ofReal_pow (by positivity) 2
  calc ∫⁻ ω, ENNReal.ofReal (jDefect (c ω) (hc ω) n k p q) ^ 2 ∂μ
      ≤ ∫⁻ ω, ENNReal.ofReal (((triadicIndex d (n - k)).card : ℝ)⁻¹) *
        ∑ y ∈ triadicIndex d (n - k), ENNReal.ofReal
          (‖coarseA (c ω) (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc ω e)‖ +
            Q * ‖coarseB (c ω) (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc ω e)‖ +
              (1 + Q)) ^ 2 ∂μ := lintegral_mono hpt
    _ = ENNReal.ofReal (((triadicIndex d (n - k)).card : ℝ)⁻¹) *
        ∑ y ∈ triadicIndex d (n - k), ∫⁻ ω, ENNReal.ofReal
          (‖coarseA (c ω) (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc ω e)‖ +
            Q * ‖coarseB (c ω) (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc ω e)‖ +
              (1 + Q)) ^ 2 ∂μ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum _ hGm]
    _ ≤ ENNReal.ofReal (((triadicIndex d (n - k)).card : ℝ)⁻¹) *
        ∑ y ∈ triadicIndex d (n - k),
          ENNReal.ofReal ((d * M + Q * (d * M) + (1 + Q)) ^ 2) := by
        gcongr with y hy
        exact lintegral_sq_norm_add_le hM hQ hc hcm hmom _ (Nat.one_le_pow _ _ (by norm_num))
    _ = ENNReal.ofReal ((d * M + Q * (d * M) + (1 + Q)) ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← mul_assoc,
          ← ENNReal.ofReal_mul hK0, inv_mul_cancel₀ hcard, ENNReal.ofReal_one, one_mul]

end Majorant

/-- **Mean and second moment of the additivity defect**: for a stationary law with moment bound and
scalar means, `jDefect` is integrable with mean `((a_k − a_n)|p|² + (b_k − b_n)|q|²)/2`, and, if
`|p|² ≤ 1` and `|q|² ≤ Q`, its second moment is at most a constant `C(d, M, Q)`. -/
theorem exists_jDefect_moments (M Q : ℝ) (hM : 1 ≤ M) (hQ : 0 ≤ Q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (c : Ω → Edge d → ℝ) (hc : ∀ ω e, 0 < c ω e), (∀ e, Measurable fun ω => c ω e) →
      IsEdgeShiftStationary (μ.map c) → MomentBound μ c M 1 → MomentBound μ c M 2 →
      ∀ a b : ℕ → ℝ,
      (∀ n i j, ∫ ω, triadicA c hc n ω i j ∂μ = a n * (1 : Matrix (Fin d) (Fin d) ℝ) i j ∧
        ∫ ω, triadicB c hc n ω i j ∂μ = b n * (1 : Matrix (Fin d) (Fin d) ℝ) i j) →
      ∀ (n k : ℕ) (p q : Fin d → ℝ), k ≤ n → p ⬝ᵥ p ≤ 1 → q ⬝ᵥ q ≤ Q →
      Integrable (fun ω => jDefect (c ω) (hc ω) n k p q) μ ∧
        ∫ ω, jDefect (c ω) (hc ω) n k p q ∂μ =
          ((a k - a n) * (p ⬝ᵥ p) + (b k - b n) * (q ⬝ᵥ q)) / 2 ∧
        ∫⁻ ω, ENNReal.ofReal (jDefect (c ω) (hc ω) n k p q) ^ 2 ∂μ ≤ ENNReal.ofReal C := by
  classical
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hM0 : 0 ≤ M := by linarith
  refine ⟨(d * M + Q * (d * M) + (1 + Q)) ^ 2, by positivity, ?_⟩
  intro Ω _ μ _ c hc hcm hst hmom1 hmom2 a b hab n k p q hkn hp hq
  have hy := fun y : Fin d → ℕ =>
    integrable_jValue_and_integral_eq hc hcm hst hmom1 hab (triadicCorner 0 k y) k p q
  have hz := integrable_jValue_and_integral_eq hc hcm hst hmom1 hab 0 n p q
  have hcard : ((triadicIndex d (n - k)).card : ℝ) ≠ 0 := by
    rw [card_triadicIndex_eq_pow]
    positivity
  have hsum : Integrable (fun ω => ∑ y ∈ triadicIndex d (n - k),
      jValue (c ω) (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc ω e) p q) μ :=
    integrable_finsetSum _ fun y _ => (hy y).1
  refine ⟨?_, ?_, ?_⟩
  · unfold jDefect
    exact (hsum.const_mul _).sub hz.1
  · unfold jDefect
    rw [integral_sub (hsum.const_mul _) hz.1, integral_const_mul,
      integral_finsetSum _ fun y _ => (hy y).1]
    simp only [(hy _).2, hz.2, Finset.sum_const, nsmul_eq_mul]
    field_simp
    ring
  · exact lintegral_sq_jDefect_le hM hQ hc hcm hmom2 hkn p q hp hq

end LatticeHC

end
