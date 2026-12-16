import LatticeHC.Support.AppendixA.CoarseDefs
import LatticeHC.Support.TwoScale.TrialPair

/-!
# The expected tile-error and strip terms

Step 3 of the proof of `e:general-dirichlet` and `e:general-bracket`: for a law with
`E c_e, E c_e⁻¹ ≤ M` and deterministic slopes with
`|∇ū − ξ_y| ≤ ε₁` on the tiles and `|∇ū| ≤ ε₂` on the cube, the expected tile-error and strip
terms of the duality gap are at most `2M(1 + D²)L²(ε₁² Σ_y Σ_{e⊂□_y}
W_y + ε₂² Σ_e ρ_e)`, since `(c − D)²/c ≤ 2c + 2D²/c`.
-/

open LatticeProb MeasureTheory

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- Pointwise bound `(c − D)²/c ≤ 2c + 2D²c⁻¹` for `c > 0`. -/
theorem sq_sub_div_le_two_mul_add_inv {c D : ℝ} (hc : 0 < c) :
    (c - D) ^ 2 / c ≤ 2 * c + 2 * D ^ 2 * c⁻¹ := by
  rw [div_le_iff₀ hc]
  have h : (2 * c + 2 * D ^ 2 * c⁻¹) * c = 2 * c ^ 2 + 2 * D ^ 2 := by
    field_simp
  rw [h]
  nlinarith [sq_nonneg (c + D)]

/-- A weighted summand `w (c − D)² a² / c` with `a² ≤ ε²` and `w ≥ 0` is at most
`w ε² (2c + 2D²c⁻¹)`. -/
theorem weighted_sq_sub_div_le {w a ε c D : ℝ} (hw : 0 ≤ w) (ha : a ^ 2 ≤ ε ^ 2) (hc : 0 < c) :
    w * (c - D) ^ 2 * a ^ 2 / c ≤ w * ε ^ 2 * (2 * c + 2 * D ^ 2 * c⁻¹) := by
  calc w * (c - D) ^ 2 * a ^ 2 / c = (w * a ^ 2) * ((c - D) ^ 2 / c) := by ring
    _ ≤ (w * ε ^ 2) * (2 * c + 2 * D ^ 2 * c⁻¹) :=
      mul_le_mul (mul_le_mul_of_nonneg_left ha hw) (sq_sub_div_le_two_mul_add_inv hc)
        (div_nonneg (sq_nonneg _) hc.le) (mul_nonneg hw (sq_nonneg _))

/-- The expectation of the nonnegative combination `α c_e + β c_e⁻¹` of a conductance and its
inverse is at most `(α + β) M` under the first-moment bound. -/
theorem lintegral_ofReal_mul_add_mul_inv_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {M : ℝ} (hM : 0 ≤ M) (c : Ω → Edge d → ℝ) (hc : ∀ ω e, 0 < c ω e)
    (hcm : ∀ e, Measurable fun ω => c ω e) (hmom : MomentBound μ c M 1) (e : Edge d) {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    ∫⁻ ω, ENNReal.ofReal (α * c ω e + β * (c ω e)⁻¹) ∂μ ≤ ENNReal.ofReal ((α + β) * M) := by
  obtain ⟨h1, h2⟩ := hmom e
  have h1' : ∫⁻ ω, ENNReal.ofReal (c ω e) ∂μ ≤ ENNReal.ofReal M := by
    simpa only [ENNReal.rpow_one] using h1
  have h2' : ∫⁻ ω, ENNReal.ofReal ((c ω e)⁻¹) ∂μ ≤ ENNReal.ofReal M := by
    have : ∀ ω, ENNReal.ofReal (c ω e) ^ (-(1 : ℝ)) = ENNReal.ofReal ((c ω e)⁻¹) := fun ω => by
      rw [ENNReal.rpow_neg_one, ENNReal.ofReal_inv_of_pos (hc ω e)]
    simp only [this, ENNReal.rpow_one] at h2
    exact h2
  have hm1 : Measurable fun ω => ENNReal.ofReal (c ω e) := (hcm e).ennreal_ofReal
  have hm2 : Measurable fun ω => ENNReal.ofReal ((c ω e)⁻¹) := (hcm e).inv.ennreal_ofReal
  calc ∫⁻ ω, ENNReal.ofReal (α * c ω e + β * (c ω e)⁻¹) ∂μ
      = ∫⁻ ω, (ENNReal.ofReal α * ENNReal.ofReal (c ω e) +
          ENNReal.ofReal β * ENNReal.ofReal ((c ω e)⁻¹)) ∂μ := by
        refine lintegral_congr fun ω => ?_
        rw [ENNReal.ofReal_add (mul_nonneg hα (hc ω e).le)
          (mul_nonneg hβ (inv_nonneg.2 (hc ω e).le)), ENNReal.ofReal_mul hα,
          ENNReal.ofReal_mul hβ]
    _ = ENNReal.ofReal α * ∫⁻ ω, ENNReal.ofReal (c ω e) ∂μ +
          ENNReal.ofReal β * ∫⁻ ω, ENNReal.ofReal ((c ω e)⁻¹) ∂μ := by
        rw [lintegral_add_left (hm1.const_mul _), lintegral_const_mul _ hm1,
          lintegral_const_mul _ hm2]
    _ ≤ ENNReal.ofReal α * ENNReal.ofReal M + ENNReal.ofReal β * ENNReal.ofReal M := by
        gcongr
    _ = ENNReal.ofReal ((α + β) * M) := by
        rw [add_mul, ENNReal.ofReal_add (mul_nonneg hα hM) (mul_nonneg hβ hM),
          ENNReal.ofReal_mul hα, ENNReal.ofReal_mul hβ]

/-- The expectation of a finite sum of nonnegative measurable real functions under `ofReal` is the
sum of the expectations (the hypotheses are only needed for the indices in `s`). -/
theorem lintegral_ofReal_finset_sum_eq {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, ∀ ω, 0 ≤ f i ω)
    (hfm : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ ω, ENNReal.ofReal (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫⁻ ω, ENNReal.ofReal (f i ω) ∂μ := by
  have h : ∀ ω, ENNReal.ofReal (∑ i ∈ s, f i ω) = ∑ i ∈ s, ENNReal.ofReal (f i ω) := fun ω =>
    ENNReal.ofReal_sum_of_nonneg fun i hi => hf i hi ω
  simp_rw [h]
  exact lintegral_finsetSum _ fun i hi => (hfm i hi).ennreal_ofReal

/-- **From a pointwise bound by a combination of terms to an expectation bound.** If
`F ω ≤ Σ_{i ∈ s} a i * G i ω + a₀ * H ω` pointwise with `a i, a₀ ≥ 0`, the `G i` are measurable
with `E ofReal (G i) ≤ ofReal (B i)` and `0 ≤ B i`, and `E ofReal H ≤ ofReal B₀` with `0 ≤ B₀`,
then `E ofReal F ≤ ofReal (Σ_{i ∈ s} a i * B i + a₀ * B₀)`. No sign is needed on `G i` and `H`,
and neither `F` nor the remainder `H` needs to be measurable. -/
theorem lintegral_ofReal_le_sum_mul_add_of_le {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (s : Finset ι) (F H : Ω → ℝ) (G : ι → Ω → ℝ) (a B : ι → ℝ) (a₀ B₀ : ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hB : ∀ i ∈ s, 0 ≤ B i) (ha₀ : 0 ≤ a₀) (hB₀ : 0 ≤ B₀)
    (hGm : ∀ i ∈ s, Measurable (G i))
    (hF : ∀ ω, F ω ≤ ∑ i ∈ s, a i * G i ω + a₀ * H ω)
    (hG : ∀ i ∈ s, ∫⁻ ω, ENNReal.ofReal (G i ω) ∂μ ≤ ENNReal.ofReal (B i))
    (hH : ∫⁻ ω, ENNReal.ofReal (H ω) ∂μ ≤ ENNReal.ofReal B₀) :
    ∫⁻ ω, ENNReal.ofReal (F ω) ∂μ ≤ ENNReal.ofReal (∑ i ∈ s, a i * B i + a₀ * B₀) := by
  have hGm' : ∀ i ∈ s, Measurable fun ω => ENNReal.ofReal (a i) * ENNReal.ofReal (G i ω) :=
    fun i hi => (hGm i hi).ennreal_ofReal.const_mul _
  have hpt : ∀ ω, ENNReal.ofReal (F ω) ≤ ∑ i ∈ s, ENNReal.ofReal (a i) * ENNReal.ofReal (G i ω) +
      ENNReal.ofReal a₀ * ENNReal.ofReal (H ω) := fun ω => by
    refine (ENNReal.ofReal_le_ofReal (hF ω)).trans (ENNReal.ofReal_add_le.trans
      (add_le_add ?_ (ENNReal.ofReal_mul ha₀).le))
    refine (Finset.le_sum_of_subadditive ENNReal.ofReal ENNReal.ofReal_zero.le
      (fun _ _ => ENNReal.ofReal_add_le) s _).trans (Finset.sum_le_sum fun i hi => ?_)
    exact (ENNReal.ofReal_mul (ha i hi)).le
  calc ∫⁻ ω, ENNReal.ofReal (F ω) ∂μ
      ≤ ∫⁻ ω, (∑ i ∈ s, ENNReal.ofReal (a i) * ENNReal.ofReal (G i ω) +
          ENNReal.ofReal a₀ * ENNReal.ofReal (H ω)) ∂μ := lintegral_mono hpt
    _ = ∑ i ∈ s, ENNReal.ofReal (a i) * ∫⁻ ω, ENNReal.ofReal (G i ω) ∂μ +
          ENNReal.ofReal a₀ * ∫⁻ ω, ENNReal.ofReal (H ω) ∂μ := by
        rw [lintegral_add_left (Finset.measurable_sum _ hGm'), lintegral_finsetSum _ hGm',
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ∑ i ∈ s, ENNReal.ofReal (a i) * ENNReal.ofReal (B i) +
          ENNReal.ofReal a₀ * ENNReal.ofReal B₀ := by
        gcongr with i hi
        exact hG i hi
    _ = ENNReal.ofReal (∑ i ∈ s, a i * B i + a₀ * B₀) := by
        have hnn : ∀ i ∈ s, 0 ≤ a i * B i := fun i hi => mul_nonneg (ha i hi) (hB i hi)
        rw [ENNReal.ofReal_add (Finset.sum_nonneg hnn) (mul_nonneg ha₀ hB₀),
          ENNReal.ofReal_sum_of_nonneg hnn, ENNReal.ofReal_mul ha₀]
        exact congrArg (· + _)
          (Finset.sum_congr rfl fun i hi => (ENNReal.ofReal_mul (ha i hi)).symm)

/-- **The expected tile-error and strip terms of the duality gap** (Step 3 of the proof of
`e:general-dirichlet` and `e:general-bracket`): for a law with `E c_e, E c_e⁻¹ ≤ M`
(`MomentBound … 1`), nonnegative weights `W y e`, `ρ e` and
deterministic slopes with
`|∇ū(e) − ξ_y e.2| ≤ ε₁` on the edges of each tile and `|∇ū(e)| ≤ ε₂` on the edges of the cube,
`E[L² Σ_y Σ_{e ⊂ □_y} W_y(e)(c_e − D)²(∇ū(e) − ξ_y)²/c_e
+ L² Σ_{e ⊂ cube} ρ_e (c_e − D)²(∇ū(e))²/c_e]
≤ 2 M (1 + D²) L² (ε₁² Σ_y Σ_{e ⊂ □_y} W_y(e) + ε₂² Σ_e ρ_e)`, since
`(c − D)²/c ≤ 2c + 2D²/c`. -/
theorem lintegral_tile_error_and_strip_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {M : ℝ} (hM : 0 ≤ M) (c : Ω → Edge d → ℝ) (hc : ∀ ω e, 0 < c ω e)
    (hcm : ∀ e, Measurable fun ω => c ω e) (hmom : MomentBound μ c M 1) (D : ℝ) (L r : ℕ)
    (ū : Site d → ℝ) (ξ : (Fin d → ℕ) → Fin d → ℝ) (W : (Fin d → ℕ) → Edge d → ℝ)
    (ρ : Edge d → ℝ) (hW : ∀ y e, 0 ≤ W y e) (hρ : ∀ e, 0 ≤ ρ e) (ε₁ ε₂ : ℝ)
    (h₁ : ∀ y ∈ tileIndex d L r, ∀ e ∈ edgesOf (tileCorner r y) r,
      |(ū e.tgt - ū e.src) - ξ y e.2| ≤ ε₁)
    (h₂ : ∀ e ∈ edgesOf (0 : Site d) L, |ū e.tgt - ū e.src| ≤ ε₂) :
    ∫⁻ ω, ENNReal.ofReal ((L : ℝ) ^ 2 * ∑ y ∈ tileIndex d L r, ∑ e ∈ edgesOf (tileCorner r y) r,
          W y e * (c ω e - D) ^ 2 * ((ū e.tgt - ū e.src) - ξ y e.2) ^ 2 / c ω e +
        (L : ℝ) ^ 2 * ∑ e ∈ edgesOf (0 : Site d) L,
          ρ e * (c ω e - D) ^ 2 * (ū e.tgt - ū e.src) ^ 2 / c ω e) ∂μ ≤
      ENNReal.ofReal (2 * M * (1 + D ^ 2) * (L : ℝ) ^ 2 *
        (ε₁ ^ 2 * ∑ y ∈ tileIndex d L r, ∑ e ∈ edgesOf (tileCorner r y) r, W y e +
          ε₂ ^ 2 * ∑ e ∈ edgesOf (0 : Site d) L, ρ e)) := by
  set α₁ : (Fin d → ℕ) → Edge d → ℝ := fun y e => 2 * (L : ℝ) ^ 2 * W y e * ε₁ ^ 2 with hα₁
  set α₂ : Edge d → ℝ := fun e => 2 * (L : ℝ) ^ 2 * ρ e * ε₂ ^ 2 with hα₂
  have hα₁0 : ∀ y e, 0 ≤ α₁ y e := fun y e => by
    have := hW y e
    positivity
  have hα₂0 : ∀ e, 0 ≤ α₂ e := fun e => by
    have := hρ e
    positivity
  have hD2 : 0 ≤ D ^ 2 := sq_nonneg D
  have hmeas : ∀ (e : Edge d) (a b : ℝ),
      Measurable fun ω => a * c ω e + b * (c ω e)⁻¹ := fun e a b =>
    ((hcm e).const_mul a).add ((hcm e).inv.const_mul b)
  have hnn : ∀ (e : Edge d) (a b : ℝ), 0 ≤ a → 0 ≤ b → ∀ ω, 0 ≤ a * c ω e + b * (c ω e)⁻¹ :=
    fun e a b ha hb ω =>
      add_nonneg (mul_nonneg ha (hc ω e).le) (mul_nonneg hb (inv_nonneg.2 (hc ω e).le))
  have key : ∀ ω, (L : ℝ) ^ 2 * ∑ y ∈ tileIndex d L r, ∑ e ∈ edgesOf (tileCorner r y) r,
          W y e * (c ω e - D) ^ 2 * ((ū e.tgt - ū e.src) - ξ y e.2) ^ 2 / c ω e +
        (L : ℝ) ^ 2 * ∑ e ∈ edgesOf (0 : Site d) L,
          ρ e * (c ω e - D) ^ 2 * (ū e.tgt - ū e.src) ^ 2 / c ω e ≤
      ∑ y ∈ tileIndex d L r, ∑ e ∈ edgesOf (tileCorner r y) r,
          (α₁ y e * c ω e + (α₁ y e * D ^ 2) * (c ω e)⁻¹) +
        ∑ e ∈ edgesOf (0 : Site d) L, (α₂ e * c ω e + (α₂ e * D ^ 2) * (c ω e)⁻¹) := by
    intro ω
    simp only [Finset.mul_sum]
    refine add_le_add (Finset.sum_le_sum fun y hy => Finset.sum_le_sum fun e he => ?_)
      (Finset.sum_le_sum fun e he => ?_)
    · have h := weighted_sq_sub_div_le (D := D) (hW y e) (a := (ū e.tgt - ū e.src) - ξ y e.2)
        (ε := ε₁) (abs_le.1 (h₁ y hy e he) |> fun h => sq_le_sq' h.1 h.2) (hc ω e)
      have hL : 0 ≤ (L : ℝ) ^ 2 := sq_nonneg _
      calc (L : ℝ) ^ 2 * (W y e * (c ω e - D) ^ 2 * ((ū e.tgt - ū e.src) - ξ y e.2) ^ 2 / c ω e)
          ≤ (L : ℝ) ^ 2 * (W y e * ε₁ ^ 2 * (2 * c ω e + 2 * D ^ 2 * (c ω e)⁻¹)) :=
            mul_le_mul_of_nonneg_left h hL
        _ = α₁ y e * c ω e + (α₁ y e * D ^ 2) * (c ω e)⁻¹ := by simp only [hα₁]; ring
    · have h := weighted_sq_sub_div_le (D := D) (hρ e) (a := ū e.tgt - ū e.src)
        (ε := ε₂) (abs_le.1 (h₂ e he) |> fun h => sq_le_sq' h.1 h.2) (hc ω e)
      have hL : 0 ≤ (L : ℝ) ^ 2 := sq_nonneg _
      calc (L : ℝ) ^ 2 * (ρ e * (c ω e - D) ^ 2 * (ū e.tgt - ū e.src) ^ 2 / c ω e)
          ≤ (L : ℝ) ^ 2 * (ρ e * ε₂ ^ 2 * (2 * c ω e + 2 * D ^ 2 * (c ω e)⁻¹)) :=
            mul_le_mul_of_nonneg_left h hL
        _ = α₂ e * c ω e + (α₂ e * D ^ 2) * (c ω e)⁻¹ := by simp only [hα₂]; ring
  have hZ1 : ∀ y e ω, 0 ≤ α₁ y e * c ω e + (α₁ y e * D ^ 2) * (c ω e)⁻¹ :=
    fun y e => hnn e _ _ (hα₁0 y e) (mul_nonneg (hα₁0 y e) hD2)
  have hZ2 : ∀ e ω, 0 ≤ α₂ e * c ω e + (α₂ e * D ^ 2) * (c ω e)⁻¹ :=
    fun e => hnn e _ _ (hα₂0 e) (mul_nonneg (hα₂0 e) hD2)
  have hint1 : ∀ y ω, 0 ≤ ∑ e ∈ edgesOf (tileCorner r y) r,
      (α₁ y e * c ω e + (α₁ y e * D ^ 2) * (c ω e)⁻¹) := fun y ω =>
    Finset.sum_nonneg fun e _ => hZ1 y e ω
  have hint1m : ∀ y, Measurable fun ω => ∑ e ∈ edgesOf (tileCorner r y) r,
      (α₁ y e * c ω e + (α₁ y e * D ^ 2) * (c ω e)⁻¹) := fun y =>
    Finset.measurable_sum _ fun e _ => hmeas e _ _
  have hout1 : ∀ ω, 0 ≤ ∑ y ∈ tileIndex d L r, ∑ e ∈ edgesOf (tileCorner r y) r,
      (α₁ y e * c ω e + (α₁ y e * D ^ 2) * (c ω e)⁻¹) := fun ω =>
    Finset.sum_nonneg fun y _ => hint1 y ω
  have hout1m : Measurable fun ω => ∑ y ∈ tileIndex d L r, ∑ e ∈ edgesOf (tileCorner r y) r,
      (α₁ y e * c ω e + (α₁ y e * D ^ 2) * (c ω e)⁻¹) :=
    Finset.measurable_sum _ fun y _ => hint1m y
  have hout2 : ∀ ω, 0 ≤ ∑ e ∈ edgesOf (0 : Site d) L,
      (α₂ e * c ω e + (α₂ e * D ^ 2) * (c ω e)⁻¹) := fun ω =>
    Finset.sum_nonneg fun e _ => hZ2 e ω
  have hout2m : Measurable fun ω => ∑ e ∈ edgesOf (0 : Site d) L,
      (α₂ e * c ω e + (α₂ e * D ^ 2) * (c ω e)⁻¹) :=
    Finset.measurable_sum _ fun e _ => hmeas e _ _
  have hS1 : ∫⁻ ω, ENNReal.ofReal (∑ y ∈ tileIndex d L r, ∑ e ∈ edgesOf (tileCorner r y) r,
      (α₁ y e * c ω e + (α₁ y e * D ^ 2) * (c ω e)⁻¹)) ∂μ ≤
      ENNReal.ofReal (∑ y ∈ tileIndex d L r, ∑ e ∈ edgesOf (tileCorner r y) r,
        (α₁ y e + α₁ y e * D ^ 2) * M) := by
    have hcoef : ∀ y e, 0 ≤ (α₁ y e + α₁ y e * D ^ 2) * M := fun y e =>
      mul_nonneg (add_nonneg (hα₁0 y e) (mul_nonneg (hα₁0 y e) hD2)) hM
    rw [lintegral_ofReal_finset_sum_eq μ (tileIndex d L r)
      (fun y ω => ∑ e ∈ edgesOf (tileCorner r y) r,
        (α₁ y e * c ω e + (α₁ y e * D ^ 2) * (c ω e)⁻¹)) (fun y _ => hint1 y)
      (fun y _ => hint1m y),
      ENNReal.ofReal_sum_of_nonneg fun y _ => Finset.sum_nonneg fun e _ => hcoef y e]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [lintegral_ofReal_finset_sum_eq μ _
      (fun e ω => α₁ y e * c ω e + (α₁ y e * D ^ 2) * (c ω e)⁻¹) (fun e _ => hZ1 y e)
      (fun e _ => hmeas e _ _), ENNReal.ofReal_sum_of_nonneg fun e _ => hcoef y e]
    exact Finset.sum_le_sum fun e _ => lintegral_ofReal_mul_add_mul_inv_le μ hM c hc hcm hmom e
      (hα₁0 y e) (mul_nonneg (hα₁0 y e) hD2)
  have hS2 : ∫⁻ ω, ENNReal.ofReal (∑ e ∈ edgesOf (0 : Site d) L,
      (α₂ e * c ω e + (α₂ e * D ^ 2) * (c ω e)⁻¹)) ∂μ ≤
      ENNReal.ofReal (∑ e ∈ edgesOf (0 : Site d) L, (α₂ e + α₂ e * D ^ 2) * M) := by
    have hcoef : ∀ e, 0 ≤ (α₂ e + α₂ e * D ^ 2) * M := fun e =>
      mul_nonneg (add_nonneg (hα₂0 e) (mul_nonneg (hα₂0 e) hD2)) hM
    rw [lintegral_ofReal_finset_sum_eq μ _
      (fun e ω => α₂ e * c ω e + (α₂ e * D ^ 2) * (c ω e)⁻¹) (fun e _ => hZ2 e)
      (fun e _ => hmeas e _ _), ENNReal.ofReal_sum_of_nonneg fun e _ => hcoef e]
    exact Finset.sum_le_sum fun e _ => lintegral_ofReal_mul_add_mul_inv_le μ hM c hc hcm hmom e
      (hα₂0 e) (mul_nonneg (hα₂0 e) hD2)
  have hsum1 : ∑ y ∈ tileIndex d L r, ∑ e ∈ edgesOf (tileCorner r y) r,
      (α₁ y e + α₁ y e * D ^ 2) * M = 2 * M * (1 + D ^ 2) * (L : ℝ) ^ 2 *
        (ε₁ ^ 2 * ∑ y ∈ tileIndex d L r, ∑ e ∈ edgesOf (tileCorner r y) r, W y e) := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun e _ => ?_
    simp only [hα₁]
    ring
  have hsum2 : ∑ e ∈ edgesOf (0 : Site d) L, (α₂ e + α₂ e * D ^ 2) * M =
      2 * M * (1 + D ^ 2) * (L : ℝ) ^ 2 * (ε₂ ^ 2 * ∑ e ∈ edgesOf (0 : Site d) L, ρ e) := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [hα₂]
    ring
  have hnn1 : 0 ≤ ∑ y ∈ tileIndex d L r, ∑ e ∈ edgesOf (tileCorner r y) r,
      (α₁ y e + α₁ y e * D ^ 2) * M :=
    Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun e _ =>
      mul_nonneg (add_nonneg (hα₁0 y e) (mul_nonneg (hα₁0 y e) hD2)) hM
  have hnn2 : 0 ≤ ∑ e ∈ edgesOf (0 : Site d) L, (α₂ e + α₂ e * D ^ 2) * M :=
    Finset.sum_nonneg fun e _ =>
      mul_nonneg (add_nonneg (hα₂0 e) (mul_nonneg (hα₂0 e) hD2)) hM
  refine le_trans (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (key ω)) ?_
  calc ∫⁻ ω, ENNReal.ofReal (∑ y ∈ tileIndex d L r, ∑ e ∈ edgesOf (tileCorner r y) r,
          (α₁ y e * c ω e + (α₁ y e * D ^ 2) * (c ω e)⁻¹) +
        ∑ e ∈ edgesOf (0 : Site d) L, (α₂ e * c ω e + (α₂ e * D ^ 2) * (c ω e)⁻¹)) ∂μ
      = ∫⁻ ω, (ENNReal.ofReal (∑ y ∈ tileIndex d L r, ∑ e ∈ edgesOf (tileCorner r y) r,
          (α₁ y e * c ω e + (α₁ y e * D ^ 2) * (c ω e)⁻¹)) +
        ENNReal.ofReal (∑ e ∈ edgesOf (0 : Site d) L,
          (α₂ e * c ω e + (α₂ e * D ^ 2) * (c ω e)⁻¹))) ∂μ :=
        lintegral_congr fun ω => ENNReal.ofReal_add (hout1 ω) (hout2 ω)
    _ = ∫⁻ ω, ENNReal.ofReal (∑ y ∈ tileIndex d L r, ∑ e ∈ edgesOf (tileCorner r y) r,
          (α₁ y e * c ω e + (α₁ y e * D ^ 2) * (c ω e)⁻¹)) ∂μ +
        ∫⁻ ω, ENNReal.ofReal (∑ e ∈ edgesOf (0 : Site d) L,
          (α₂ e * c ω e + (α₂ e * D ^ 2) * (c ω e)⁻¹)) ∂μ :=
        lintegral_add_left hout1m.ennreal_ofReal _
    _ ≤ ENNReal.ofReal (∑ y ∈ tileIndex d L r, ∑ e ∈ edgesOf (tileCorner r y) r,
          (α₁ y e + α₁ y e * D ^ 2) * M) +
        ENNReal.ofReal (∑ e ∈ edgesOf (0 : Site d) L, (α₂ e + α₂ e * D ^ 2) * M) :=
        add_le_add hS1 hS2
    _ = ENNReal.ofReal (2 * M * (1 + D ^ 2) * (L : ℝ) ^ 2 *
        (ε₁ ^ 2 * ∑ y ∈ tileIndex d L r, ∑ e ∈ edgesOf (tileCorner r y) r, W y e +
          ε₂ ^ 2 * ∑ e ∈ edgesOf (0 : Site d) L, ρ e)) := by
        rw [← ENNReal.ofReal_add hnn1 hnn2, hsum1, hsum2, ← mul_add]

end LatticeHC

end
