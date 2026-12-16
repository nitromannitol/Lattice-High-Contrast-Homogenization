import LatticeHC.Support.TwoScale.EnergyPointwise
import LatticeHC.Support.TwoScale.GapMean

/-!
# The tile, strip and quadratic terms of the trial energy error

Step 3 of the proof of `e:general-dirichlet` and `e:general-bracket`, term by term: the pointwise
bound `abs_trial_energy_sub_le` is restated with the affine tile energy `Σ_{e⊂□_y} w c ξ²` in place
of `r^d ξ·A ξ` (since `ξ·A ξ = ℰ_y(u_D) ≤ ℰ_y(ξ·x)`), and each term of the resulting majorant is
bounded in expectation for a law with `E c_e ≤ M`: the tile term (Cauchy–Schwarz in the
environment), the strip term and the absolute quadratic term of the coarse matrices. The sum of
these bounds is assembled in `EnergyMean`.
-/

open LatticeProb Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- The expectation of `α c_e + β` with constants `α, β ≥ 0` is at most `α M + β`. -/
theorem lintegral_ofReal_mul_add_const_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {M : ℝ} (hM : 0 ≤ M) (c : Ω → Edge d → ℝ) (hc : ∀ ω e, 0 < c ω e)
    (hcm : ∀ e, Measurable fun ω => c ω e) (hmom : MomentBound μ c M 1) (e : Edge d) {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    ∫⁻ ω, ENNReal.ofReal (α * c ω e + β) ∂μ ≤ ENNReal.ofReal (α * M + β) := by
  have h := lintegral_ofReal_mul_add_mul_inv_le μ hM c hc hcm hmom e hα (le_refl (0 : ℝ))
  simp only [zero_mul, add_zero] at h
  have hpt : ∀ ω, ENNReal.ofReal (α * c ω e + β) =
      ENNReal.ofReal (α * c ω e) + ENNReal.ofReal β := fun ω =>
    ENNReal.ofReal_add (mul_nonneg hα (hc ω e).le) hβ
  simp_rw [hpt]
  rw [lintegral_add_left ((hcm e).const_mul α).ennreal_ofReal, lintegral_const, measure_univ,
    mul_one, ENNReal.ofReal_add (mul_nonneg hα hM) hβ]
  exact add_le_add_left h _

/-- The expectation of `Σ_{e ∈ t} (α_e c_e + β_e)` with constants `α_e, β_e ≥ 0` is at most
`Σ_{e ∈ t} (α_e M + β_e)`. -/
theorem lintegral_ofReal_sum_mul_add_const_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {M : ℝ} (hM : 0 ≤ M) (c : Ω → Edge d → ℝ) (hc : ∀ ω e, 0 < c ω e)
    (hcm : ∀ e, Measurable fun ω => c ω e) (hmom : MomentBound μ c M 1) (t : Finset (Edge d))
    (α β : Edge d → ℝ) (hα : ∀ e, 0 ≤ α e) (hβ : ∀ e, 0 ≤ β e) :
    ∫⁻ ω, ENNReal.ofReal (∑ e ∈ t, (α e * c ω e + β e)) ∂μ ≤
      ENNReal.ofReal (∑ e ∈ t, (α e * M + β e)) := by
  rw [lintegral_ofReal_finset_sum_eq μ t (fun e ω => α e * c ω e + β e)
    (fun e _ ω => add_nonneg (mul_nonneg (hα e) (hc ω e).le) (hβ e))
    (fun e _ => ((hcm e).const_mul (α e)).add_const (β e)),
    ENNReal.ofReal_sum_of_nonneg fun e _ => add_nonneg (mul_nonneg (hα e) hM) (hβ e)]
  exact Finset.sum_le_sum fun e _ =>
    lintegral_ofReal_mul_add_const_le μ hM c hc hcm hmom e (hα e) (hβ e)

/-- **Cauchy–Schwarz in `ω`**: for measurable `X, Y ≥ 0` with `E X ≤ a` and `E Y ≤ b`,
`E √X √Y ≤ √a √b`. -/
theorem lintegral_ofReal_sqrt_mul_sqrt_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X Y : Ω → ℝ) (hX : Measurable X) (hY : Measurable Y) (hX0 : ∀ ω, 0 ≤ X ω)
    (hY0 : ∀ ω, 0 ≤ Y ω) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hXa : ∫⁻ ω, ENNReal.ofReal (X ω) ∂μ ≤ ENNReal.ofReal a)
    (hYb : ∫⁻ ω, ENNReal.ofReal (Y ω) ∂μ ≤ ENNReal.ofReal b) :
    ∫⁻ ω, ENNReal.ofReal (Real.sqrt (X ω) * Real.sqrt (Y ω)) ∂μ ≤
      ENNReal.ofReal (Real.sqrt a * Real.sqrt b) := by
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq μ (p := 2) (q := 2) Real.HolderConjugate.two_two
    (f := fun ω => ENNReal.ofReal (Real.sqrt (X ω)))
    (g := fun ω => ENNReal.ofReal (Real.sqrt (Y ω)))
    (hX.sqrt.ennreal_ofReal.aemeasurable) (hY.sqrt.ennreal_ofReal.aemeasurable)
  have h1 : ∀ (Z : Ω → ℝ), (∀ ω, 0 ≤ Z ω) →
      ∫⁻ ω, ENNReal.ofReal (Real.sqrt (Z ω)) ^ (2 : ℝ) ∂μ = ∫⁻ ω, ENNReal.ofReal (Z ω) ∂μ :=
    fun Z hZ => lintegral_congr fun ω => by
      rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (hZ ω)]
  have h2 : ∀ {z : ℝ}, 0 ≤ z → ENNReal.ofReal z ^ (1 / (2 : ℝ)) = ENNReal.ofReal (Real.sqrt z) :=
    fun hz => by
      rw [ENNReal.ofReal_rpow_of_nonneg hz (by norm_num), Real.sqrt_eq_rpow, one_div]
  have h3 : ∀ {Z : Ω → ℝ} {z : ℝ}, (∀ ω, 0 ≤ Z ω) → 0 ≤ z →
      ∫⁻ ω, ENNReal.ofReal (Z ω) ∂μ ≤ ENNReal.ofReal z →
      (∫⁻ ω, ENNReal.ofReal (Real.sqrt (Z ω)) ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) ≤
        ENNReal.ofReal (Real.sqrt z) := fun hZ hz h => by
    rw [h1 _ hZ, ← h2 hz]
    exact ENNReal.rpow_le_rpow h (by norm_num)
  calc ∫⁻ ω, ENNReal.ofReal (Real.sqrt (X ω) * Real.sqrt (Y ω)) ∂μ
      = ∫⁻ ω, ((fun ω => ENNReal.ofReal (Real.sqrt (X ω))) *
          fun ω => ENNReal.ofReal (Real.sqrt (Y ω))) ω ∂μ :=
        lintegral_congr fun ω => ENNReal.ofReal_mul (Real.sqrt_nonneg _)
    _ ≤ _ := hcs
    _ ≤ ENNReal.ofReal (Real.sqrt a) * ENNReal.ofReal (Real.sqrt b) :=
        mul_le_mul' (h3 hX0 ha hXa) (h3 hY0 hb hYb)
    _ = _ := (ENNReal.ofReal_mul (Real.sqrt_nonneg _)).symm

/-- **The expectation of a tile term, abstractly**: if `X, Y, Z ≥ 0` are measurable with
`E X ≤ a`, `E Y ≤ b`, `E Z ≤ z`, and `0 ≤ T ≤ τ` is a constant, then
`E (2 √X √Y + Z + T) ≤ 2 √a √b + z + τ`. -/
theorem lintegral_ofReal_two_mul_sqrt_add_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X Y Z : Ω → ℝ) (hX : Measurable X) (hY : Measurable Y)
    (hZ : Measurable Z) (hX0 : ∀ ω, 0 ≤ X ω) (hY0 : ∀ ω, 0 ≤ Y ω) (hZ0 : ∀ ω, 0 ≤ Z ω)
    {a b z T τ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : 0 ≤ z) (hT : 0 ≤ T) (hTτ : T ≤ τ)
    (hXa : ∫⁻ ω, ENNReal.ofReal (X ω) ∂μ ≤ ENNReal.ofReal a)
    (hYb : ∫⁻ ω, ENNReal.ofReal (Y ω) ∂μ ≤ ENNReal.ofReal b)
    (hZz : ∫⁻ ω, ENNReal.ofReal (Z ω) ∂μ ≤ ENNReal.ofReal z) :
    ∫⁻ ω, ENNReal.ofReal (2 * Real.sqrt (X ω) * Real.sqrt (Y ω) + Z ω + T) ∂μ ≤
      ENNReal.ofReal (2 * (Real.sqrt a * Real.sqrt b) + z + τ) := by
  have hS0 : ∀ ω, 0 ≤ 2 * Real.sqrt (X ω) * Real.sqrt (Y ω) := fun ω => by positivity
  have hSm : Measurable fun ω => 2 * Real.sqrt (X ω) * Real.sqrt (Y ω) :=
    (hX.sqrt.const_mul 2).mul hY.sqrt
  have hpt : ∀ ω, ENNReal.ofReal (2 * Real.sqrt (X ω) * Real.sqrt (Y ω) + Z ω + T) =
      ENNReal.ofReal (2 * Real.sqrt (X ω) * Real.sqrt (Y ω)) + ENNReal.ofReal (Z ω) +
        ENNReal.ofReal T := fun ω => by
    rw [ENNReal.ofReal_add (add_nonneg (hS0 ω) (hZ0 ω)) hT,
      ENNReal.ofReal_add (hS0 ω) (hZ0 ω)]
  have hcs := lintegral_ofReal_sqrt_mul_sqrt_le μ X Y hX hY hX0 hY0 ha hb hXa hYb
  have hS : ∫⁻ ω, ENNReal.ofReal (2 * Real.sqrt (X ω) * Real.sqrt (Y ω)) ∂μ ≤
      ENNReal.ofReal (2 * (Real.sqrt a * Real.sqrt b)) := by
    have : ∀ ω, 2 * Real.sqrt (X ω) * Real.sqrt (Y ω) =
        2 * (Real.sqrt (X ω) * Real.sqrt (Y ω)) := fun ω => by ring
    simp_rw [this]
    simp_rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul_right hcs _
  have hSZ : Measurable fun ω => ENNReal.ofReal (2 * Real.sqrt (X ω) * Real.sqrt (Y ω)) +
      ENNReal.ofReal (Z ω) := hSm.ennreal_ofReal.add hZ.ennreal_ofReal
  simp_rw [hpt]
  rw [lintegral_add_left hSZ, lintegral_add_left hSm.ennreal_ofReal, lintegral_const,
    measure_univ, mul_one,
    ENNReal.ofReal_add (by positivity : 0 ≤ 2 * (Real.sqrt a * Real.sqrt b) + z) (hT.trans hTτ),
    ENNReal.ofReal_add (by positivity) hz]
  gcongr

/-- **The expected tile term**: for a law with `E c_e ≤ M`, nonnegative weights `w`, slopes `ξ`
and errors `δ` with `|ξ| ≤ κ`, `|δ| ≤ ε` on the edges `t` of a tile, `Σ w ξ² ≤ A`, `Σ w ≤ W`,
`M A ≤ u²`, `M ε² W ≤ v²`, the expectation of
`2 (Σ w c ξ²)^{1/2} (Σ w c δ²)^{1/2} + Σ w (c + D) δ² + 2 D Σ w |ξ| |δ|` is at most
`2 u v + (M + D) ε² W + 2 D κ ε W`. -/
theorem lintegral_ofReal_tile_term_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {M : ℝ} (hM : 0 ≤ M) (c : Ω → Edge d → ℝ) (hc : ∀ ω e, 0 < c ω e)
    (hcm : ∀ e, Measurable fun ω => c ω e) (hmom : MomentBound μ c M 1) {D : ℝ} (hD : 0 ≤ D)
    (t : Finset (Edge d)) (w ξ δ : Edge d → ℝ) (hw : ∀ e, 0 ≤ w e) {κ ε A W u v : ℝ}
    (hκ : 0 ≤ κ) (hε : 0 ≤ ε) (hξ : ∀ e ∈ t, |ξ e| ≤ κ) (hδ : ∀ e ∈ t, |δ e| ≤ ε)
    (hA : ∑ e ∈ t, w e * ξ e ^ 2 ≤ A) (hW : ∑ e ∈ t, w e ≤ W) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hMA : M * A ≤ u ^ 2) (hMW : M * (ε ^ 2 * W) ≤ v ^ 2) :
    ∫⁻ ω, ENNReal.ofReal (2 * Real.sqrt (∑ e ∈ t, w e * c ω e * ξ e ^ 2) *
          Real.sqrt (∑ e ∈ t, w e * c ω e * δ e ^ 2) +
        ∑ e ∈ t, w e * (c ω e + D) * δ e ^ 2 + 2 * D * ∑ e ∈ t, w e * |ξ e| * |δ e|) ∂μ ≤
      ENNReal.ofReal (2 * (u * v) + (M + D) * (ε ^ 2 * W) + 2 * D * (κ * ε * W)) := by
  have hw1 : ∀ e, 0 ≤ w e * ξ e ^ 2 := fun e => mul_nonneg (hw e) (sq_nonneg _)
  have hw2 : ∀ e, 0 ≤ w e * δ e ^ 2 := fun e => mul_nonneg (hw e) (sq_nonneg _)
  have hD2 : ∀ e, 0 ≤ D * (w e * δ e ^ 2) := fun e => mul_nonneg hD (hw2 e)
  have hsumW : 0 ≤ ∑ e ∈ t, w e := Finset.sum_nonneg fun e _ => hw e
  have hW0 : 0 ≤ W := hsumW.trans hW
  have hδsq : ∑ e ∈ t, w e * δ e ^ 2 ≤ ε ^ 2 * W := by
    calc ∑ e ∈ t, w e * δ e ^ 2 ≤ ∑ e ∈ t, w e * ε ^ 2 := Finset.sum_le_sum fun e he =>
          mul_le_mul_of_nonneg_left (sq_le_sq' (abs_le.1 (hδ e he)).1 (abs_le.1 (hδ e he)).2)
            (hw e)
      _ = ε ^ 2 * ∑ e ∈ t, w e := by rw [← Finset.sum_mul, mul_comm]
      _ ≤ ε ^ 2 * W := mul_le_mul_of_nonneg_left hW (sq_nonneg _)
  have hX := lintegral_ofReal_sum_mul_add_const_le μ hM c hc hcm hmom t
    (fun e => w e * ξ e ^ 2) (fun _ => 0) hw1 (fun _ => le_rfl)
  have hY := lintegral_ofReal_sum_mul_add_const_le μ hM c hc hcm hmom t
    (fun e => w e * δ e ^ 2) (fun _ => 0) hw2 (fun _ => le_rfl)
  have hZ := lintegral_ofReal_sum_mul_add_const_le μ hM c hc hcm hmom t
    (fun e => w e * δ e ^ 2) (fun e => D * (w e * δ e ^ 2)) hw2 hD2
  have hT0 : 0 ≤ 2 * D * ∑ e ∈ t, w e * |ξ e| * |δ e| :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun e _ =>
      mul_nonneg (mul_nonneg (hw e) (abs_nonneg _)) (abs_nonneg _))
  have hTτ : 2 * D * ∑ e ∈ t, w e * |ξ e| * |δ e| ≤ 2 * D * (κ * ε * W) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ∑ e ∈ t, w e * |ξ e| * |δ e| ≤ ∑ e ∈ t, w e * (κ * ε) :=
          Finset.sum_le_sum fun e he => by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_mul (hξ e he) (hδ e he) (abs_nonneg _) hκ)
              (hw e)
      _ = (κ * ε) * ∑ e ∈ t, w e := by rw [← Finset.sum_mul, mul_comm]
      _ ≤ (κ * ε) * W := mul_le_mul_of_nonneg_left hW (mul_nonneg hκ hε)
      _ = κ * ε * W := rfl
  have hXa : ∫⁻ ω, ENNReal.ofReal (∑ e ∈ t, w e * c ω e * ξ e ^ 2) ∂μ ≤ ENNReal.ofReal (u ^ 2) := by
    calc ∫⁻ ω, ENNReal.ofReal (∑ e ∈ t, w e * c ω e * ξ e ^ 2) ∂μ
        = ∫⁻ ω, ENNReal.ofReal (∑ e ∈ t, ((w e * ξ e ^ 2) * c ω e + 0)) ∂μ :=
          lintegral_congr fun ω => by
            congr 1
            exact Finset.sum_congr rfl fun e _ => by ring
      _ ≤ ENNReal.ofReal (∑ e ∈ t, ((w e * ξ e ^ 2) * M + 0)) := hX
      _ ≤ ENNReal.ofReal (u ^ 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have : ∑ e ∈ t, ((w e * ξ e ^ 2) * M + 0) = M * ∑ e ∈ t, w e * ξ e ^ 2 := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun e _ => by ring
          rw [this]
          exact (mul_le_mul_of_nonneg_left hA hM).trans hMA
  have hYb : ∫⁻ ω, ENNReal.ofReal (∑ e ∈ t, w e * c ω e * δ e ^ 2) ∂μ ≤ ENNReal.ofReal (v ^ 2) := by
    calc ∫⁻ ω, ENNReal.ofReal (∑ e ∈ t, w e * c ω e * δ e ^ 2) ∂μ
        = ∫⁻ ω, ENNReal.ofReal (∑ e ∈ t, ((w e * δ e ^ 2) * c ω e + 0)) ∂μ :=
          lintegral_congr fun ω => by
            congr 1
            exact Finset.sum_congr rfl fun e _ => by ring
      _ ≤ ENNReal.ofReal (∑ e ∈ t, ((w e * δ e ^ 2) * M + 0)) := hY
      _ ≤ ENNReal.ofReal (v ^ 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have : ∑ e ∈ t, ((w e * δ e ^ 2) * M + 0) = M * ∑ e ∈ t, w e * δ e ^ 2 := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun e _ => by ring
          rw [this]
          exact (mul_le_mul_of_nonneg_left hδsq hM).trans hMW
  have hZz : ∫⁻ ω, ENNReal.ofReal (∑ e ∈ t, w e * (c ω e + D) * δ e ^ 2) ∂μ ≤
      ENNReal.ofReal ((M + D) * (ε ^ 2 * W)) := by
    calc ∫⁻ ω, ENNReal.ofReal (∑ e ∈ t, w e * (c ω e + D) * δ e ^ 2) ∂μ
        = ∫⁻ ω, ENNReal.ofReal (∑ e ∈ t,
            ((w e * δ e ^ 2) * c ω e + D * (w e * δ e ^ 2))) ∂μ :=
          lintegral_congr fun ω => by
            congr 1
            exact Finset.sum_congr rfl fun e _ => by ring
      _ ≤ ENNReal.ofReal (∑ e ∈ t, ((w e * δ e ^ 2) * M + D * (w e * δ e ^ 2))) := hZ
      _ ≤ ENNReal.ofReal ((M + D) * (ε ^ 2 * W)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have : ∑ e ∈ t, ((w e * δ e ^ 2) * M + D * (w e * δ e ^ 2)) =
              (M + D) * ∑ e ∈ t, w e * δ e ^ 2 := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun e _ => by ring
          rw [this]
          exact mul_le_mul_of_nonneg_left hδsq (by positivity)
  have h := lintegral_ofReal_two_mul_sqrt_add_le μ
    (fun ω => ∑ e ∈ t, w e * c ω e * ξ e ^ 2) (fun ω => ∑ e ∈ t, w e * c ω e * δ e ^ 2)
    (fun ω => ∑ e ∈ t, w e * (c ω e + D) * δ e ^ 2)
    (Finset.measurable_sum _ fun e _ => (measurable_const.mul (hcm e)).mul measurable_const)
    (Finset.measurable_sum _ fun e _ => (measurable_const.mul (hcm e)).mul measurable_const)
    (Finset.measurable_sum _ fun e _ =>
      (measurable_const.mul ((hcm e).add_const D)).mul measurable_const)
    (fun ω => Finset.sum_nonneg fun e _ =>
      mul_nonneg (mul_nonneg (hw e) (hc ω e).le) (sq_nonneg _))
    (fun ω => Finset.sum_nonneg fun e _ =>
      mul_nonneg (mul_nonneg (hw e) (hc ω e).le) (sq_nonneg _))
    (fun ω => Finset.sum_nonneg fun e _ =>
      mul_nonneg (mul_nonneg (hw e) (add_nonneg (hc ω e).le hD)) (sq_nonneg _))
    (sq_nonneg u) (sq_nonneg v) (by positivity) hT0 hTτ hXa hYb hZz
  rwa [Real.sqrt_sq hu, Real.sqrt_sq hv] at h

/-- **The expected absolute quadratic term of a finite family of random matrices.** If
`ξ y · ξ y ≤ K` and `E ‖P y‖ ≤ C_r` for every `y ∈ s`, then
`E |Σ_y ξ_y·P_y ξ_y| ≤ #s · K C_r`, since `|ξ·Zξ| ≤ ‖Z‖ |ξ|²`. -/
theorem lintegral_ofReal_abs_sum_quadratic_le {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (s : Finset ι) (ξ : ι → Fin d → ℝ)
    (P : ι → Ω → Matrix (Fin d) (Fin d) ℝ) (K Cr : ℝ) (hK : 0 ≤ K)
    (hξ : ∀ y ∈ s, ξ y ⬝ᵥ ξ y ≤ K) (hPm : ∀ y ∈ s, Measurable fun ω => ‖P y ω‖ₑ)
    (hrate : ∀ y ∈ s, ∫⁻ ω, ‖P y ω‖ₑ ∂μ ≤ ENNReal.ofReal Cr) :
    ∫⁻ ω, ENNReal.ofReal |∑ y ∈ s, ξ y ⬝ᵥ (P y ω *ᵥ ξ y)| ∂μ ≤
      ENNReal.ofReal (s.card * K * Cr) := by
  have hterm : ∀ y ∈ s, ∀ ω, |ξ y ⬝ᵥ (P y ω *ᵥ ξ y)| ≤ K * ‖P y ω‖ := by
    intro y hy ω
    calc |ξ y ⬝ᵥ (P y ω *ᵥ ξ y)| ≤ ‖P y ω‖ * (ξ y ⬝ᵥ ξ y) :=
          abs_dotProduct_mulVec_le_opNorm (P y ω) (ξ y)
      _ ≤ ‖P y ω‖ * K := mul_le_mul_of_nonneg_left (hξ y hy) (norm_nonneg _)
      _ = K * ‖P y ω‖ := mul_comm _ _
  refine lintegral_ofReal_le_card_mul_of_le_sum μ s
    (fun ω => |∑ y ∈ s, ξ y ⬝ᵥ (P y ω *ᵥ ξ y)|) (fun y ω => ‖P y ω‖) hK
    (fun y _ ω => norm_nonneg _) (fun y hy => ?_)
    (fun ω => (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun y hy => hterm y hy ω)) (fun y hy => ?_)
  · simpa only [ofReal_norm] using hPm y hy
  · simpa only [ofReal_norm] using hrate y hy

/-- **The Dirichlet energy is at most the affine energy**: the optimizer `u_D` of slope `p` has
`p·A p = ℰ_□(u_D) ≤ ℰ_□(p·x)`, and `ℰ_□(p·x) = L^{-d} Σ w c p_{j(e)}²`. -/
theorem pow_mul_dotProduct_coarseA_le {c : Edge d → ℝ} {z : Site d} {L : ℕ}
    {hc : ∀ e ∈ edgesOf z L, 0 < c e} {p q : Fin d → ℝ} {uN uD : Site d → ℝ}
    (h : IsOptimizerPair c z L hc p q uN uD) (hL : (L : ℝ) ^ d ≠ 0) :
    (L : ℝ) ^ d * (p ⬝ᵥ (coarseA c z L hc *ᵥ p)) ≤
      ∑ e ∈ edgesOf z L, faceWeight z L e * c e * p e.2 ^ 2 := by
  have h2 : cubeEnergy c z L (affine p) = ((L : ℝ) ^ d)⁻¹ *
      ∑ e ∈ edgesOf z L, faceWeight z L e * c e * p e.2 ^ 2 := by
    unfold cubeEnergy
    simp only [affine_tgt_sub_src]
  have h3 : p ⬝ᵥ (coarseA c z L hc *ᵥ p) ≤ ((L : ℝ) ^ d)⁻¹ *
      ∑ e ∈ edgesOf z L, faceWeight z L e * c e * p e.2 ^ 2 := by
    rw [← h2, ← h.2.2.2.1]
    exact h.cubeEnergy_le_affine
  calc (L : ℝ) ^ d * (p ⬝ᵥ (coarseA c z L hc *ᵥ p))
      ≤ (L : ℝ) ^ d * (((L : ℝ) ^ d)⁻¹ *
          ∑ e ∈ edgesOf z L, faceWeight z L e * c e * p e.2 ^ 2) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hL, one_mul]

/-- **The energy of the trial function, pointwise, with the affine tile energy**: the bound
`abs_trial_energy_sub_le` with `(r^d ξ·A ξ)^{1/2}` replaced by the larger `(Σ_{e⊂□_y} w c ξ²)^{1/2}`
(since `ξ·A ξ = ℰ_y(u_D) ≤ ℰ_y(ξ·x)`), for the energy minus `L² D cubeAvg|∇ū|²` itself, at the
price of the term `L^{2−d} r^d |Σ_y ξ_y·(A_y − D)ξ_y|`. -/
theorem abs_trial_energy_sub_le_majorant (c : Edge d → ℝ) (hc : ∀ e, 0 < c e) (D : ℝ)
    (hD : 0 ≤ D) (L r : ℕ) (ū : Site d → ℝ) (uN uD : (Fin d → ℕ) → Site d → ℝ)
    (hpair : ∀ y, IsOptimizerPair c (tileCorner r y) r (fun e _ => hc e) (tileSlope ū r y)
      (D • tileSlope ū r y) (uN y) (uD y)) :
    |(L : ℝ) ^ 2 * cubeAvg 0 L (fun e => c e *
          (trialFunction L r ū uD e.tgt - trialFunction L r ū uD e.src) ^ 2) -
        (L : ℝ) ^ 2 * D * cubeAvg 0 L (fun e => (ū e.tgt - ū e.src) ^ 2)| ≤
      (L : ℝ) ^ 2 * ((L : ℝ) ^ d)⁻¹ *
        (∑ y ∈ tileIndex d L r,
            (2 * Real.sqrt (∑ e ∈ edgesOf (tileCorner r y) r, faceWeight (tileCorner r y) r e *
                c e * tileSlope ū r y e.2 ^ 2) *
              Real.sqrt (∑ e ∈ edgesOf (tileCorner r y) r, faceWeight (tileCorner r y) r e *
                c e * ((ū e.tgt - ū e.src) - tileSlope ū r y e.2) ^ 2) +
            ∑ e ∈ edgesOf (tileCorner r y) r, faceWeight (tileCorner r y) r e * (c e + D) *
              ((ū e.tgt - ū e.src) - tileSlope ū r y e.2) ^ 2 +
            2 * D * ∑ e ∈ edgesOf (tileCorner r y) r, faceWeight (tileCorner r y) r e *
              |tileSlope ū r y e.2| * |(ū e.tgt - ū e.src) - tileSlope ū r y e.2|) +
          ∑ e ∈ edgesOf (0 : Site d) L,
            (faceWeight 0 L e - ∑ y ∈ tileIndex d L r,
              (if e ∈ edgesOf (tileCorner r y) r then faceWeight (tileCorner r y) r e else 0)) *
              (c e + D) * (ū e.tgt - ū e.src) ^ 2) +
      (L : ℝ) ^ 2 * ((L : ℝ) ^ d)⁻¹ * (r : ℝ) ^ d *
        |∑ y ∈ tileIndex d L r,
          tileSlope ū r y ⬝ᵥ ((coarseA c (tileCorner r y) r (fun e _ => hc e) -
            D • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ tileSlope ū r y)| := by
  have h := abs_trial_energy_sub_le c hc D hD L r ū uN uD hpair
  set b : ℝ := (L : ℝ) ^ 2 * ((L : ℝ) ^ d)⁻¹ with hb
  have hb0 : 0 ≤ b := by positivity
  set SQ : ℝ := ∑ y ∈ tileIndex d L r,
    tileSlope ū r y ⬝ᵥ ((coarseA c (tileCorner r y) r (fun e _ => hc e) -
      D • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ tileSlope ū r y) with hSQ
  set E₁ : ℝ := (L : ℝ) ^ 2 * cubeAvg 0 L (fun e => c e *
    (trialFunction L r ū uD e.tgt - trialFunction L r ū uD e.src) ^ 2) -
      (L : ℝ) ^ 2 * D * cubeAvg 0 L (fun e => (ū e.tgt - ū e.src) ^ 2) with hE₁
  have hsplit : E₁ = (E₁ - b * (r : ℝ) ^ d * SQ) + b * (r : ℝ) ^ d * SQ := by ring
  have habs : |b * (r : ℝ) ^ d * SQ| = b * (r : ℝ) ^ d * |SQ| := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
  have hmaj : ∀ y ∈ tileIndex d L r,
      Real.sqrt ((r : ℝ) ^ d * (tileSlope ū r y ⬝ᵥ
        (coarseA c (tileCorner r y) r (fun e _ => hc e) *ᵥ tileSlope ū r y))) ≤
      Real.sqrt (∑ e ∈ edgesOf (tileCorner r y) r, faceWeight (tileCorner r y) r e *
        c e * tileSlope ū r y e.2 ^ 2) := fun y hy =>
    Real.sqrt_le_sqrt (pow_mul_dotProduct_coarseA_le (hpair y)
      (natCast_pow_ne_zero_of_mem_tileIndex hy))
  refine (congrArg abs hsplit).le.trans ((abs_add_le _ _).trans (add_le_add ?_ habs.le))
  refine h.trans (mul_le_mul_of_nonneg_left (add_le_add_left (Finset.sum_le_sum fun y hy => ?_) _)
    hb0)
  have := hmaj y hy
  gcongr

/-- **The expected strip term**: for a law with `E c_e ≤ M`, nonnegative weights `ρ`, values
`|a| ≤ κ` on the edges `t` and `Σ ρ ≤ σ`, the expectation of `Σ ρ (c + D) a²` is at most
`(M + D) κ² σ`. -/
theorem lintegral_ofReal_strip_term_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {M : ℝ} (hM : 0 ≤ M) (c : Ω → Edge d → ℝ) (hc : ∀ ω e, 0 < c ω e)
    (hcm : ∀ e, Measurable fun ω => c ω e) (hmom : MomentBound μ c M 1) {D : ℝ} (hD : 0 ≤ D)
    (t : Finset (Edge d)) (ρ a : Edge d → ℝ) (hρ : ∀ e, 0 ≤ ρ e) {κ σ : ℝ}
    (ha : ∀ e ∈ t, |a e| ≤ κ) (hσ : ∑ e ∈ t, ρ e ≤ σ) :
    ∫⁻ ω, ENNReal.ofReal (∑ e ∈ t, ρ e * (c ω e + D) * a e ^ 2) ∂μ ≤
      ENNReal.ofReal ((M + D) * (κ ^ 2 * σ)) := by
  have hρ1 : ∀ e, 0 ≤ ρ e * a e ^ 2 := fun e => mul_nonneg (hρ e) (sq_nonneg _)
  have hD1 : ∀ e, 0 ≤ D * (ρ e * a e ^ 2) := fun e => mul_nonneg hD (hρ1 e)
  have h := lintegral_ofReal_sum_mul_add_const_le μ hM c hc hcm hmom t
    (fun e => ρ e * a e ^ 2) (fun e => D * (ρ e * a e ^ 2)) hρ1 hD1
  calc ∫⁻ ω, ENNReal.ofReal (∑ e ∈ t, ρ e * (c ω e + D) * a e ^ 2) ∂μ
      = ∫⁻ ω, ENNReal.ofReal (∑ e ∈ t,
          ((ρ e * a e ^ 2) * c ω e + D * (ρ e * a e ^ 2))) ∂μ :=
        lintegral_congr fun ω => by
          congr 1
          exact Finset.sum_congr rfl fun e _ => by ring
    _ ≤ ENNReal.ofReal (∑ e ∈ t, ((ρ e * a e ^ 2) * M + D * (ρ e * a e ^ 2))) := h
    _ ≤ ENNReal.ofReal ((M + D) * (κ ^ 2 * σ)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have e1 : ∑ e ∈ t, ((ρ e * a e ^ 2) * M + D * (ρ e * a e ^ 2)) =
            (M + D) * ∑ e ∈ t, ρ e * a e ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun e _ => by ring
        rw [e1]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc ∑ e ∈ t, ρ e * a e ^ 2 ≤ ∑ e ∈ t, ρ e * κ ^ 2 := Finset.sum_le_sum fun e he =>
              mul_le_mul_of_nonneg_left (sq_le_sq' (abs_le.1 (ha e he)).1 (abs_le.1 (ha e he)).2)
                (hρ e)
          _ = κ ^ 2 * ∑ e ∈ t, ρ e := by rw [← Finset.sum_mul, mul_comm]
          _ ≤ κ ^ 2 * σ := mul_le_mul_of_nonneg_left hσ (sq_nonneg _)

/-- **The tile term is measurable**: for `c` measurable in `ω` on every edge, the expression
`2 * √(∑ e ∈ t, w e * c ω e * ξ e ^ 2) * √(∑ e ∈ t, w e * c ω e * δ e ^ 2) +
∑ e ∈ t, w e * (c ω e + D) * δ e ^ 2 + 2 * D * ∑ e ∈ t, w e * |ξ e| * |δ e|`
is measurable in `ω`. -/
theorem measurable_tile_term {Ω : Type*} [MeasurableSpace Ω] (c : Ω → Edge d → ℝ)
    (hcm : ∀ e, Measurable fun ω => c ω e) (D : ℝ) (t : Finset (Edge d)) (w ξ δ : Edge d → ℝ) :
    Measurable (fun ω => 2 * Real.sqrt (∑ e ∈ t, w e * c ω e * ξ e ^ 2) *
          Real.sqrt (∑ e ∈ t, w e * c ω e * δ e ^ 2) +
        ∑ e ∈ t, w e * (c ω e + D) * δ e ^ 2 + 2 * D * ∑ e ∈ t, w e * |ξ e| * |δ e|) :=
  (((Finset.measurable_sum _ fun e _ =>
        (measurable_const.mul (hcm e)).mul measurable_const).sqrt.const_mul 2).mul
      (Finset.measurable_sum _ fun e _ =>
        (measurable_const.mul (hcm e)).mul measurable_const).sqrt).add
      (Finset.measurable_sum _ fun e _ =>
        (measurable_const.mul ((hcm e).add_const D)).mul measurable_const) |>.add_const _

end LatticeHC

end
