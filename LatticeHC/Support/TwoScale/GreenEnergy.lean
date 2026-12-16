import LatticeHC.Support.AppendixA.CoarseDefs
import LatticeHC.Support.TwoScale.BoxPairSum
import LatticeHC.Support.TwoScale.GreenGradSum
import LatticeHC.Support.WeakNorm.TailMean

/-!
# The expected energy of the Green flow

Step 3 of the proof of `e:general-dirichlet` and `e:general-bracket`: if `E c_e^{±2} ≤ M²` and the
weights satisfy the second bound of (H3), the Green flow `I` of the source `(m − 1)F` with `|F| ≤ B`
has `E[L^{−d} Σ_e I_e²/(w_e c_e)] ≤ C M³ B²/L`: Hölder, (H3) for each edge, the sum over edges of
products of kernel gradients, and the box pair sum.
-/

open LatticeProb MeasureTheory

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- The face weight is at least `2^{-d}`: at most `d` faces contain an edge. -/
theorem half_pow_le_faceWeight (z : Site d) (L : ℕ) (e : Edge d) :
    (1 / 2 : ℝ) ^ d ≤ faceWeight z L e := by
  unfold faceWeight
  refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
  unfold faceCount
  calc _ ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_filter_le _ _
    _ = d := by simp

/-- **Per-edge energy bound**: Hölder (`E[J² c⁻¹] ≤ ‖J‖₄² ‖c⁻¹‖₂`) for a flow value `J` with
`‖J‖₄ ≤ M √K`, a conductance with `E c⁻² ≤ M²` and a weight `w` with `w⁻¹ ≤ A`. -/
theorem lintegral_ofReal_sq_div_mul_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {J c : Ω → ℝ} (hJ : Measurable J) (hc : ∀ ω, 0 < c ω)
    (hcm : Measurable c) {w A M K : ℝ} (hw : 0 < w) (hwA : w⁻¹ ≤ A) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hcM : ∫⁻ ω, ENNReal.ofReal (c ω) ^ (-(2 : ℝ)) ∂μ ≤ ENNReal.ofReal M ^ (2 : ℝ))
    (hJ4 : eLpNorm J 4 μ ≤ ENNReal.ofReal (M * Real.sqrt K)) :
    ∫⁻ ω, ENNReal.ofReal (J ω ^ 2 / (w * c ω)) ∂μ ≤ ENNReal.ofReal (A * M ^ 3 * K) := by
  have hA : 0 ≤ A := (inv_pos.2 hw).le.trans hwA
  set g : Ω → ENNReal := fun ω => ENNReal.ofReal (c ω)⁻¹ with hg
  have hgm : Measurable g := ENNReal.measurable_ofReal.comp hcm.inv
  have hpt : ∀ ω, ENNReal.ofReal (J ω ^ 2 / (w * c ω)) ≤
      ENNReal.ofReal A * (ENNReal.ofReal (J ω ^ 2) * g ω) := by
    intro ω
    have hcp := hc ω
    rw [hg, ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul hA]
    refine ENNReal.ofReal_le_ofReal ?_
    calc J ω ^ 2 / (w * c ω) = w⁻¹ * (J ω ^ 2 * (c ω)⁻¹) := by field_simp
      _ ≤ A * (J ω ^ 2 * (c ω)⁻¹) :=
          mul_le_mul_of_nonneg_right hwA (mul_nonneg (sq_nonneg _) (inv_nonneg.2 hcp.le))
  have hH := lintegral_ofReal_mul_le_rpow_mul_rpow (μ := μ) (f := fun ω => J ω ^ 2)
    (hJ.pow_const 2) (fun ω => sq_nonneg _) hgm (r := 2) le_rfl
  have hP1 : (∫⁻ ω, ENNReal.ofReal (J ω ^ 2) ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) ≤
      ENNReal.ofReal (M ^ 2 * K) := by
    have h4 : (∫⁻ ω, ENNReal.ofReal (J ω ^ 2) ^ (2 : ℝ) ∂μ) ^ (1 / (4 : ℝ)) ≤
        ENNReal.ofReal (M * Real.sqrt K) := by
      refine le_trans (le_of_eq ?_) hJ4
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
      simp only [ENNReal.toReal_ofNat]
      congr 1
      refine lintegral_congr fun ω => ?_
      rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num),
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
      congr 1
      rw [Real.rpow_two, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        Even.pow_abs (by decide)]
      ring
    calc (∫⁻ ω, ENNReal.ofReal (J ω ^ 2) ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))
        = ((∫⁻ ω, ENNReal.ofReal (J ω ^ 2) ^ (2 : ℝ) ∂μ) ^ (1 / (4 : ℝ))) ^ (2 : ℝ) := by
          rw [← ENNReal.rpow_mul]
          norm_num
      _ ≤ ENNReal.ofReal (M * Real.sqrt K) ^ (2 : ℝ) := ENNReal.rpow_le_rpow h4 (by norm_num)
      _ = ENNReal.ofReal (M ^ 2 * K) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hM (Real.sqrt_nonneg _)) (by norm_num),
            Real.rpow_two, mul_pow, Real.sq_sqrt hK]
  have hP2 : (∫⁻ ω, g ω ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) ≤ ENNReal.ofReal M := by
    have hgc : ∀ ω, g ω ^ (2 : ℝ) = ENNReal.ofReal (c ω) ^ (-(2 : ℝ)) := by
      intro ω
      rw [hg]
      simp only
      rw [ENNReal.ofReal_inv_of_pos (hc ω), ENNReal.inv_rpow, ENNReal.rpow_neg]
    simp_rw [hgc]
    calc (∫⁻ ω, ENNReal.ofReal (c ω) ^ (-(2 : ℝ)) ∂μ) ^ (1 / (2 : ℝ))
        ≤ (ENNReal.ofReal M ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := ENNReal.rpow_le_rpow hcM (by norm_num)
      _ = ENNReal.ofReal M := by
          rw [← ENNReal.rpow_mul]
          norm_num
  calc ∫⁻ ω, ENNReal.ofReal (J ω ^ 2 / (w * c ω)) ∂μ
      ≤ ∫⁻ ω, ENNReal.ofReal A * (ENNReal.ofReal (J ω ^ 2) * g ω) ∂μ := lintegral_mono hpt
    _ = ENNReal.ofReal A * ∫⁻ ω, ENNReal.ofReal (J ω ^ 2) * g ω ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal A * (ENNReal.ofReal (M ^ 2 * K) * ENNReal.ofReal M) := by
        gcongr
        exact hH.trans (mul_le_mul' hP1 hP2)
    _ = ENNReal.ofReal (A * M ^ 3 * K) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hA]
        congr 1
        ring

/-- The deterministic coefficients `L⁻¹ F(x) ∇G₀(· − x)(e)` (with `G₀ = srwGreenInf/(2d)`) of the
`e`-th component of the Green flow of `(m − 1) F` against `m − 1` on the open box, zero outside
it. -/
def greenEdgeCoeff (L : ℕ) (F : Site d → ℝ) (e : Edge d) (x : Site d) : ℝ :=
  if x ∈ openBox d L then
    (L : ℝ)⁻¹ * (F x * ((srwGreenInf d (e.tgt - x) - srwGreenInf d (e.src - x)) / (2 * d)))
  else 0

/-- On an edge of the cube the Green flow of `(m − 1) F` is the linear form
`Σ_{x ∈ openBox} greenEdgeCoeff x (m x − 1)`. -/
theorem greenFlow_eq_sum_greenEdgeCoeff (L : ℕ) (F m : Site d → ℝ) {e : Edge d}
    (he : e ∈ edgesOf (0 : Site d) L) :
    greenFlow L (fun x => (m x - 1) * F x) e =
      ∑ x ∈ openBox d L, greenEdgeCoeff L F e x * (m x - 1) := by
  rw [greenFlow, if_pos he, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [greenEdgeCoeff, if_pos hx]
  ring

/-- On an edge of the cube the Green flow of `(m − 1) F` is a measurable function of the
environment when the weights `m ω x` are, being the finite linear form of
`greenFlow_eq_sum_greenEdgeCoeff`. -/
theorem measurable_greenFlow_apply {Ω : Type*} [MeasurableSpace Ω] {m : Ω → Site d → ℝ}
    (hm : ∀ x, Measurable fun ω => m ω x) (L : ℕ) (F : Site d → ℝ) {e : Edge d}
    (he : e ∈ edgesOf (0 : Site d) L) :
    Measurable fun ω => greenFlow L (fun x => (m ω x - 1) * F x) e := by
  have hJ : ∀ ω, greenFlow L (fun x => (m ω x - 1) * F x) e =
      ∑ x ∈ openBox d L, greenEdgeCoeff L F e x * (m ω x - 1) :=
    fun ω => greenFlow_eq_sum_greenEdgeCoeff L F (m ω) he
  simp_rw [hJ]
  exact Finset.measurable_sum _ fun x _ => ((hm x).sub_const 1).const_mul _

/-- The coefficient bound `|greenEdgeCoeff x| ≤ (B / L) |∇G(· − x)(e)|` for `|F| ≤ B`, `d ≥ 1`. -/
theorem abs_greenEdgeCoeff_le (hd : 1 ≤ d) (L : ℕ) {F : Site d → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hF : ∀ x, |F x| ≤ B) (e : Edge d) (x : Site d) :
    |greenEdgeCoeff L F e x| ≤
      B / L * |srwGreenInf d (e.tgt - x) - srwGreenInf d (e.src - x)| := by
  unfold greenEdgeCoeff
  split_ifs
  · have h2d : (1 : ℝ) ≤ 2 * d := by
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    rw [abs_mul, abs_mul, abs_div, abs_of_pos (by linarith : (0 : ℝ) < 2 * d), abs_inv,
      Nat.abs_cast, div_eq_inv_mul B, mul_assoc]
    gcongr ?_ * ?_
    calc |F x| * (|srwGreenInf d (e.tgt - x) - srwGreenInf d (e.src - x)| / (2 * d))
        ≤ B * |srwGreenInf d (e.tgt - x) - srwGreenInf d (e.src - x)| := by
          gcongr
          · exact hF x
          · exact div_le_self (abs_nonneg _) h2d
      _ = _ := by ring
  · rw [abs_zero]
    positivity

/-- **The kernel forms of the edge coefficients, summed over the edges**: for `d ≥ 3` there is `C`
with `Σ_{e ⊂ cube} kernelForm (openBox) (greenEdgeCoeff e) ≤ (B/L)² C L^{d+1}` whenever `|F| ≤ B`,
by the product of Green-gradient sums and the box pair sum. -/
theorem exists_sum_edgesOf_kernelForm_greenEdgeCoeff_le (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℕ) (F : Site d → ℝ) (B : ℝ), 0 ≤ B → (∀ x, |F x| ≤ B) →
      ∑ e ∈ edgesOf (0 : Site d) L, kernelForm (openBox d L) (greenEdgeCoeff L F e) ≤
        (B / L) ^ 2 * (C * (L : ℝ) ^ (d + 1)) := by
  obtain ⟨Cg, hCg, hg⟩ := exists_sum_edgesOf_greenGrad_mul_le hd
  obtain ⟨Cb, hCb, hb⟩ := exists_sum_openBox_pair_rpow_le hd
  refine ⟨Cg * Cb, mul_nonneg hCg hCb, fun L F B hB hF => ?_⟩
  set K : Site d → Site d → ℝ := fun x y => (1 + euclidNorm (x - y)) ^ (2 - (d : ℝ)) with hK
  set g : Site d → Edge d → ℝ := fun x e =>
    |srwGreenInf d (e.tgt - x) - srwGreenInf d (e.src - x)| with hgdef
  have hKnn : ∀ x y, 0 ≤ K x y := fun x y =>
    Real.rpow_nonneg (by linarith [euclidNorm_nonneg (x - y)]) _
  have hedge : ∀ e : Edge d, kernelForm (openBox d L) (greenEdgeCoeff L F e) ≤
      (B / L) ^ 2 * ∑ x ∈ openBox d L, ∑ y ∈ openBox d L, K x y * (g x e * g y e) := by
    intro e
    unfold kernelForm
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [abs_mul]
    have h1 := abs_greenEdgeCoeff_le (by omega) L hB hF e x
    have h2 := abs_greenEdgeCoeff_le (by omega) L hB hF e y
    have h3 := hKnn x y
    calc |greenEdgeCoeff L F e x| * |greenEdgeCoeff L F e y| * K x y
        ≤ (B / L * g x e) * (B / L * g y e) * K x y := by gcongr
      _ = _ := by ring
  have hKK : ∀ x y : Site d, K x y * K x y = (1 + euclidNorm (x - y)) ^ (4 - 2 * (d : ℝ)) := by
    intro x y
    rw [hK]
    simp only
    rw [← Real.rpow_add (by linarith [euclidNorm_nonneg (x - y)])]
    congr 1
    ring
  calc ∑ e ∈ edgesOf (0 : Site d) L, kernelForm (openBox d L) (greenEdgeCoeff L F e)
      ≤ ∑ e ∈ edgesOf (0 : Site d) L, (B / L) ^ 2 *
          ∑ x ∈ openBox d L, ∑ y ∈ openBox d L, K x y * (g x e * g y e) :=
        Finset.sum_le_sum fun e _ => hedge e
    _ = (B / L) ^ 2 * ∑ x ∈ openBox d L, ∑ y ∈ openBox d L,
          K x y * ∑ e ∈ edgesOf (0 : Site d) L, g x e * g y e := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]
    _ ≤ (B / L) ^ 2 * ∑ x ∈ openBox d L, ∑ y ∈ openBox d L, K x y * (Cg * K x y) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => Finset.sum_le_sum
          fun y _ => mul_le_mul_of_nonneg_left (hg L x y) (hKnn x y)) (by positivity)
    _ = (B / L) ^ 2 * (Cg * ∑ x ∈ openBox d L, ∑ y ∈ openBox d L,
          (1 + euclidNorm (x - y)) ^ (4 - 2 * (d : ℝ))) := by
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [← hKK x y]
        ring
    _ ≤ (B / L) ^ 2 * (Cg * (Cb * (L : ℝ) ^ (d + 1))) := by
        gcongr
        exact hb L
    _ = _ := by ring

/-- The kernel form is nonnegative. -/
theorem kernelForm_nonneg (U : Finset (Site d)) (a : Site d → ℝ) : 0 ≤ kernelForm U a :=
  Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
    mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by linarith [euclidNorm_nonneg (x - y)]) _)

/-- **The expected energy of the Green flow** (Step 3 of the proof of
`e:general-dirichlet` and `e:general-bracket`): there is `C(d)` such that,
if `E c_e^{±2} ≤ M²` (`MomentBound … 2`) and the weights `m` satisfy the second bound of (H3) with
constant `M`, then for every deterministic
`F` with `|F| ≤ B` the flow `I = greenFlow L ((m − 1)F)` satisfies
`E[L^{−d} Σ_{e ⊂ cube} I_e²/(w_e c_e)] ≤ C M³ B² / L`: Hölder (`E[I² c⁻¹] ≤ ‖I‖₄² ‖c⁻¹‖₂`),
`w_e ≥ 2^{1−d}`, (H3) for each edge with the deterministic coefficients
`L⁻¹F(x)∇G(· − x)(e)/(2d)`, the sum over the edges of products of kernel gradients, and the box
pair sum. -/
theorem exists_lintegral_greenFlow_energy_le (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (c : Ω → Edge d → ℝ), (∀ ω e, 0 < c ω e) → (∀ e, Measurable fun ω => c ω e) →
      ∀ (m : Ω → Site d → ℝ), (∀ x, Measurable fun ω => m ω x) → ∀ M : ℝ, 1 ≤ M →
      MomentBound μ c M 2 →
      (∀ (U : Finset (Site d)) (a : Site d → ℝ), (∀ x, x ∉ U → a x = 0) →
        eLpNorm (fun ω => ∑ x ∈ U, a x * (m ω x - 1)) 4 μ ≤
          ENNReal.ofReal (M * Real.sqrt (kernelForm U a))) →
      ∀ (L : ℕ) (F : Site d → ℝ) (B : ℝ), 0 ≤ B → (∀ x, |F x| ≤ B) →
      ∫⁻ ω, ENNReal.ofReal (((L : ℝ) ^ d)⁻¹ * ∑ e ∈ edgesOf (0 : Site d) L,
          greenFlow L (fun x => (m ω x - 1) * F x) e ^ 2 / (faceWeight 0 L e * c ω e)) ∂μ ≤
        ENNReal.ofReal (C * M ^ 3 * B ^ 2 / L) := by
  obtain ⟨Ck, hCk, hk⟩ := exists_sum_edgesOf_kernelForm_greenEdgeCoeff_le hd
  refine ⟨2 ^ d * Ck, by positivity, ?_⟩
  intro Ω _ μ _ c hc hcm m hm M hM hmom hH3 L F B hB hF
  have hM0 : 0 ≤ M := by linarith
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp [zero_pow (show d ≠ 0 by omega)]
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hwpos : ∀ e : Edge d, 0 < faceWeight (0 : Site d) L e := fun e => by
    unfold faceWeight
    positivity
  have hwinv : ∀ e : Edge d, (faceWeight (0 : Site d) L e)⁻¹ ≤ 2 ^ d := fun e => by
    have h := inv_anti₀ (by positivity) (half_pow_le_faceWeight (0 : Site d) L e)
    rwa [one_div, inv_pow, inv_inv] at h
  have hedge : ∀ e ∈ edgesOf (0 : Site d) L,
      ∫⁻ ω, ENNReal.ofReal (greenFlow L (fun x => (m ω x - 1) * F x) e ^ 2 /
          (faceWeight 0 L e * c ω e)) ∂μ ≤
        ENNReal.ofReal (2 ^ d * M ^ 3 * kernelForm (openBox d L) (greenEdgeCoeff L F e)) := by
    intro e he
    have hJ : ∀ ω, greenFlow L (fun x => (m ω x - 1) * F x) e =
        ∑ x ∈ openBox d L, greenEdgeCoeff L F e x * (m ω x - 1) :=
      fun ω => greenFlow_eq_sum_greenEdgeCoeff L F (m ω) he
    have hJm := measurable_greenFlow_apply hm L F he
    simp_rw [hJ] at hJm ⊢
    exact lintegral_ofReal_sq_div_mul_le
      (J := fun ω => ∑ x ∈ openBox d L, greenEdgeCoeff L F e x * (m ω x - 1))
      (c := fun ω => c ω e) hJm (fun ω => hc ω e)
      (hcm e) (hwpos e) (hwinv e) hM0 (kernelForm_nonneg _ _) (hmom e).2
      (hH3 (openBox d L) (greenEdgeCoeff L F e) fun x hx => by simp [greenEdgeCoeff, hx])
  have hnn : ∀ (ω : Ω) (e : Edge d), 0 ≤ greenFlow L (fun x => (m ω x - 1) * F x) e ^ 2 /
      (faceWeight 0 L e * c ω e) := fun ω e => by
    have := hwpos e
    have := hc ω e
    positivity
  have hmeas : ∀ e ∈ edgesOf (0 : Site d) L, Measurable fun ω => ENNReal.ofReal
      (greenFlow L (fun x => (m ω x - 1) * F x) e ^ 2 / (faceWeight 0 L e * c ω e)) := by
    intro e he
    exact ENNReal.measurable_ofReal.comp
      (((measurable_greenFlow_apply hm L F he).pow_const 2).div
        (measurable_const.mul (hcm e)))
  have hK := hk L F B hB hF
  calc ∫⁻ ω, ENNReal.ofReal (((L : ℝ) ^ d)⁻¹ * ∑ e ∈ edgesOf (0 : Site d) L,
          greenFlow L (fun x => (m ω x - 1) * F x) e ^ 2 / (faceWeight 0 L e * c ω e)) ∂μ
      = ∫⁻ ω, ENNReal.ofReal (((L : ℝ) ^ d)⁻¹) * ∑ e ∈ edgesOf (0 : Site d) L,
          ENNReal.ofReal (greenFlow L (fun x => (m ω x - 1) * F x) e ^ 2 /
            (faceWeight 0 L e * c ω e)) ∂μ := by
        refine lintegral_congr fun ω => ?_
        rw [ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_sum_of_nonneg fun e _ => hnn ω e]
    _ = ENNReal.ofReal (((L : ℝ) ^ d)⁻¹) * ∑ e ∈ edgesOf (0 : Site d) L,
          ∫⁻ ω, ENNReal.ofReal (greenFlow L (fun x => (m ω x - 1) * F x) e ^ 2 /
            (faceWeight 0 L e * c ω e)) ∂μ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum _ hmeas]
    _ ≤ ENNReal.ofReal (((L : ℝ) ^ d)⁻¹) * ∑ e ∈ edgesOf (0 : Site d) L,
          ENNReal.ofReal (2 ^ d * M ^ 3 * kernelForm (openBox d L) (greenEdgeCoeff L F e)) := by
        gcongr with e he
        exact hedge e he
    _ = ENNReal.ofReal (((L : ℝ) ^ d)⁻¹ * ∑ e ∈ edgesOf (0 : Site d) L,
          2 ^ d * M ^ 3 * kernelForm (openBox d L) (greenEdgeCoeff L F e)) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg fun e _ =>
          mul_nonneg (by positivity) (kernelForm_nonneg _ _)]
    _ ≤ ENNReal.ofReal ((2 ^ d * Ck) * M ^ 3 * B ^ 2 / L) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Finset.mul_sum]
        calc ((L : ℝ) ^ d)⁻¹ * (2 ^ d * M ^ 3 * ∑ e ∈ edgesOf (0 : Site d) L,
              kernelForm (openBox d L) (greenEdgeCoeff L F e))
            ≤ ((L : ℝ) ^ d)⁻¹ * (2 ^ d * M ^ 3 * ((B / L) ^ 2 * (Ck * (L : ℝ) ^ (d + 1)))) := by
              gcongr
          _ = _ := by
              field_simp
              ring

end LatticeHC

end
