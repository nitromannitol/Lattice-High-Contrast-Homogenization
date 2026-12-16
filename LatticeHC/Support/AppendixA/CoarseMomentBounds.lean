import LatticeHC.Support.AppendixA.CoarseDefs
import LatticeHC.Support.AppendixA.HypMoments

/-!
# Moment bounds from the hypotheses of Appendix A

Moment bounds `E[c_e^q + c_e^{-q}]` of all orders from the hypotheses of `p:finite-range` and from
(H1)
for `c` and for the approximations `c_R`, by Hölder's inequality in `ℝ≥0∞` (Appendix A,
`s:homogenization`).
-/

universe u

open MeasureTheory ProbabilityTheory Filter Topology LatticeProb Matrix
open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- Power mean on a probability space: a bound `∫⁻ g^p ≤ B^p` passes to every exponent
`0 ≤ q ≤ p`, giving `∫⁻ g^q ≤ B^q`. -/
lemma lintegral_rpow_le_of_le_exponent {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {g : Ω → ℝ≥0∞} (hg : AEMeasurable g μ) {B : ℝ≥0∞} {p q : ℝ}
    (hp : 0 < p) (hq : 0 ≤ q) (hqp : q ≤ p) (h : ∫⁻ ω, g ω ^ p ∂μ ≤ B ^ p) :
    ∫⁻ ω, g ω ^ q ∂μ ≤ B ^ q := by
  rcases hq.eq_or_lt with rfl | hq0
  · simp
  rcases hqp.eq_or_lt with rfl | hlt
  · exact h
  have hr : 0 < 1 / q - 1 / p := sub_pos.2 (one_div_lt_one_div_of_lt hq0 hlt)
  set r : ℝ := (1 / q - 1 / p)⁻¹ with hrdef
  have h1r : 1 / r = 1 / q - 1 / p := by
    rw [hrdef]
    simp
  have hq1 : 1 / q = 1 / p + 1 / r := by
    rw [h1r]
    ring
  have hmain := ENNReal.lintegral_Lp_mul_le_Lq_mul_Lr hq0 hlt hq1 μ hg
    (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, measure_univ] at hmain
  have hB : (∫⁻ ω, g ω ^ p ∂μ) ^ (1 / p) ≤ B := by
    calc (∫⁻ ω, g ω ^ p ∂μ) ^ (1 / p) ≤ (B ^ p) ^ (1 / p) :=
          ENNReal.rpow_le_rpow h (by positivity)
      _ = B := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]
  have h1 : (∫⁻ ω, g ω ^ q ∂μ) ^ (1 / q) ≤ B := by
    simpa using hmain.trans hB
  calc ∫⁻ ω, g ω ^ q ∂μ = ((∫⁻ ω, g ω ^ q ∂μ) ^ (1 / q)) ^ q := by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
    _ ≤ B ^ q := ENNReal.rpow_le_rpow h1 hq

/-- The moment bound of order `P > 0` on both `c_e^P` and `c_e^{-P}` gives the moment bound of
every order `0 ≤ q ≤ P`. -/
private lemma momentBound_of_moment_top {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M P q : ℝ} {c : Ω → Edge d → ℝ}
    (hcm : ∀ e, Measurable fun ω => c ω e) (hP : 0 < P) (hq : 0 ≤ q) (hqP : q ≤ P)
    (hpos : ∀ e, ∫⁻ ω, ENNReal.ofReal (c ω e) ^ P ∂μ ≤ ENNReal.ofReal M ^ P)
    (hneg : ∀ e, ∫⁻ ω, ENNReal.ofReal (c ω e) ^ (-P) ∂μ ≤ ENNReal.ofReal M ^ P) :
    MomentBound μ c M q := by
  intro e
  have hm : Measurable fun ω => ENNReal.ofReal (c ω e) := ENNReal.measurable_ofReal.comp (hcm e)
  refine ⟨lintegral_rpow_le_of_le_exponent hm.aemeasurable hP hq hqP (hpos e), ?_⟩
  have hinv : ∀ y : ℝ, ∫⁻ ω, ENNReal.ofReal (c ω e) ^ (-y) ∂μ =
      ∫⁻ ω, (ENNReal.ofReal (c ω e))⁻¹ ^ y ∂μ := fun y => by
    refine lintegral_congr fun ω => ?_
    rw [ENNReal.rpow_neg, ENNReal.inv_rpow]
  have hneg' : ∫⁻ ω, (ENNReal.ofReal (c ω e))⁻¹ ^ P ∂μ ≤ ENNReal.ofReal M ^ P := by
    rw [← hinv]
    exact hneg e
  rw [hinv]
  exact lintegral_rpow_le_of_le_exponent hm.inv.aemeasurable hP hq hqP hneg'


/-- From `(∫⁻ f)^{1/P} ≤ ofReal M` deduce `∫⁻ f ≤ ofReal M ^ P`, for `P > 0`. -/
private lemma lintegral_le_of_rpow_one_div_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ≥0∞} {M P : ℝ} (hP : 0 < P)
    (h : (∫⁻ ω, f ω ∂μ) ^ (1 / P) ≤ ENNReal.ofReal M) :
    ∫⁻ ω, f ω ∂μ ≤ ENNReal.ofReal M ^ P := by
  calc ∫⁻ ω, f ω ∂μ = ((∫⁻ ω, f ω ∂μ) ^ (1 / P)) ^ P := by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hP.ne', ENNReal.rpow_one]
    _ ≤ ENNReal.ofReal M ^ P := ENNReal.rpow_le_rpow h hP.le

/-- **Moments of a finite-range law.** `IsFiniteRangeLaw d M R μ c` gives `MomentBound μ c M q`
for `0 ≤ q ≤ P = 64(d+1)`. Route: the two summands of `(e:FR-moments)` are each at most the
sum, so `E c^{±P} ≤ M^P`; then the power mean (`eLpNorm_le_eLpNorm_of_exponent_le` on a
probability space, with `eLpNorm_eq_lintegral_rpow_enorm_toReal`) passes from `P` to `q`. -/
theorem momentBound_of_isFiniteRangeLaw {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M R : ℝ} {c : Ω → Edge d → ℝ}
    (hcm : ∀ e, Measurable fun ω => c ω e) (h : IsFiniteRangeLaw d M R μ c) {q : ℝ}
    (hq1 : 0 ≤ q) (hqP : q ≤ momentExp d) : MomentBound μ c M q := by
  have hP : 0 < momentExp d := momentExp_pos d
  refine momentBound_of_moment_top hcm hP hq1 hqP (fun e => ?_) fun e => ?_
  · exact le_trans (lintegral_mono fun ω => le_self_add)
      (lintegral_le_of_rpow_one_div_le hP (h.2.2.2 e))
  · exact le_trans (lintegral_mono fun ω => le_add_self)
      (lintegral_le_of_rpow_one_div_le hP (h.2.2.2 e))

/-- **Moments under (H1), for `c`.** `HypH1 d M μ c m cR` gives `MomentBound μ c M q` for
`0 ≤ q ≤ P`. Same route as `momentBound_of_isFiniteRangeLaw`; each of the five summands of (H1) is
at most `M^P`. -/
theorem momentBound_of_hypH1_c {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M : ℝ} {c : Ω → Edge d → ℝ} {m : Ω → Site d → ℝ}
    {cR : ℕ → Ω → Edge d → ℝ} (hcm : ∀ e, Measurable fun ω => c ω e)
    (hH1 : HypH1 d M μ c m cR) {q : ℝ} (hq : 0 ≤ q) (hqP : q ≤ momentExp d) :
    MomentBound μ c M q := by
  have hP : 0 < momentExp d := momentExp_pos d
  have hmom := fun e => hH1.2.2.2 e 0 2 le_rfl
  refine momentBound_of_moment_top hcm hP hq hqP (fun e => ?_) fun e => ?_
  · exact le_trans (lintegral_mono fun ω =>
      le_add_right (le_add_right (le_add_right le_self_add))) (hmom e)
  · exact le_trans (lintegral_mono fun ω =>
      le_add_right (le_add_right (le_add_right le_add_self))) (hmom e)

/-- **Moments under (H1), for `c_R`** (`R ≥ 2`; `c_R` need not be positive). -/
theorem momentBound_of_hypH1_cR {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M : ℝ} {c : Ω → Edge d → ℝ} {m : Ω → Site d → ℝ}
    {cR : ℕ → Ω → Edge d → ℝ} {R : ℕ} (hR : 2 ≤ R)
    (hcRm : ∀ e, Measurable fun ω => cR R ω e) (hH1 : HypH1 d M μ c m cR) {q : ℝ}
    (hq : 0 ≤ q) (hqP : q ≤ momentExp d) : MomentBound μ (cR R) M q := by
  have hP : 0 < momentExp d := momentExp_pos d
  have hmom := fun e => hH1.2.2.2 e 0 R hR
  refine momentBound_of_moment_top hcRm hP hq hqP (fun e => ?_) fun e => ?_
  · exact le_trans (lintegral_mono fun ω => le_add_right (le_add_right le_add_self)) (hmom e)
  · exact le_trans (lintegral_mono fun ω => le_add_right le_add_self) (hmom e)

end LatticeHC

end
