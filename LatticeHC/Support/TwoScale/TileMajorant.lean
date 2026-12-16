import LatticeHC.Support.TwoScale.AvgMoment
import LatticeHC.Support.TwoScale.CorrectorSource
import LatticeHC.Support.TwoScale.MomentTerms
import LatticeHC.Support.WeakNorm.OscField

/-!
# The measurable majorant of a tile

For a tile `□` of side `ℓ`, the local corrector inequality bounds the weighted square sum of a
function vanishing on the vertex boundary by `ℓ² ε` times `a b ê`, with `a = ‖m‖_{2d,□}`,
`b = ‖ν‖_{2d,□}` and `ê` the face-weighted mean of the conductances. The arithmetic-mean bound
`a b ê ≤ a³ + b³ + ê³` replaces this product by the measurable majorant `tileMajorant`. This module
bounds the weighted square sum on a tile by it, proves that it is measurable in the environment,
and that its expectation is at most `C M^{2d}` under the moment bounds of order `2d`.
-/

open LatticeProb MeasureTheory

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- For `c > 0` and `3 ≤ q`, `c³ ≤ 1 + c^q`. -/
private theorem pow_three_le_one_add_pow {c : ℝ} (hc : 0 < c) {q : ℕ} (hq : 3 ≤ q) :
    c ^ 3 ≤ 1 + c ^ q := by
  rcases le_total c 1 with h | h
  · have := pow_le_one₀ hc.le h (n := 3)
    have : 0 ≤ c ^ q := by positivity
    linarith
  · have := pow_le_pow_right₀ h hq
    have : 0 ≤ (1 : ℝ) := zero_le_one
    linarith

/-- **The three-term mean inequality in `ℝ≥0∞`**: `a b e ≤ a³ + b³ + e³`. -/
private theorem mul_mul_le_pow_three_add_pow_three_add_pow_three (a b e : ENNReal) :
    a * b * e ≤ a ^ 3 + b ^ 3 + e ^ 3 := by
  have h := prod_le_sum_pow_card (Finset.univ : Finset (Fin 3)) Finset.univ_nonempty ![a, b, e]
  simpa [Fin.prod_univ_three, Fin.sum_univ_three] using h

/-- **The measurable majorant of a tile**: `(1 + avg m^{2d}) + (1 + avg ν^{2d}) +
d² ℓ^{−d} Σ_{e ⊂ □} w_□(e) (1 + c_e^{2d})`, a bound for the cubes `‖m‖³_{2d,□}`, `‖ν‖³_{2d,□}` and
`ê³` (the face-weighted mean `ê` of the conductances) in the arithmetic-mean bound
`a b ê ≤ a³ + b³ + ê³`. -/
def tileMajorant (c : Edge d → ℝ) (m : Site d → ℝ) (z : Site d) (ℓ : ℕ) : ENNReal :=
  (1 + avg (latticeCube z ℓ) (fun x => ENNReal.ofReal (m x) ^ (2 * d : ℝ))) +
    (1 + avg (latticeCube z ℓ) (fun x => nuField c x ^ (2 * d : ℝ))) +
    ENNReal.ofReal ((d : ℝ) ^ 2 * (((ℓ : ℝ) ^ d)⁻¹ *
      ∑ e ∈ edgesOf z ℓ, faceWeight z ℓ e * (1 + c e ^ (2 * d))))

/-- **The weighted square sum on a tile is bounded by the tile majorant**: there is `C(d)` such that
for `m ≥ 0`, a cube of side `ℓ ≥ 1`, and `h` vanishing on its vertex boundary with energy at most
that of an affine function with `p_j² ≤ ε`,
`Σ_□ m h² ≤ |□| C ℓ² ε (tileMajorant)`: the local corrector inequality and
`a b ê ≤ a³ + b³ + ê³`. -/
theorem exists_ofReal_sum_mul_sq_le_card_mul_tileMajorant (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : Edge d → ℝ), (∀ e, 0 < c e) → ∀ (m : Site d → ℝ), (∀ x, 0 ≤ m x) →
      ∀ (z : Site d) (ℓ : ℕ), 1 ≤ ℓ → ∀ (h : Site d → ℝ) (p : Fin d → ℝ) (ε : ℝ),
        (∀ x ∈ vertexBoundary z ℓ, h x = 0) →
        cubeEnergy c z ℓ h ≤ cubeEnergy c z ℓ (affine p) → (∀ j, p j ^ 2 ≤ ε) →
        ENNReal.ofReal (∑ x ∈ latticeCube z ℓ, m x * h x ^ 2) ≤
          ((latticeCube z ℓ).card : ENNReal) *
            (ENNReal.ofReal (C * (ℓ : ℝ) ^ 2 * ε) * tileMajorant c m z ℓ) := by
  obtain ⟨C, hC0, hC⟩ := local_corrector hd
  refine ⟨C, hC0, ?_⟩
  intro c hc m hm z ℓ hℓ h p ε hh hen hp
  have hcard : (latticeCube z ℓ).card ≠ 0 := by
    rw [latticeCube, card_qbox]
    positivity
  have hε : 0 ≤ ε := (sq_nonneg _).trans (hp ⟨0, by omega⟩)
  have hp3 : ((3 : ℕ) : ℝ) ≤ 2 * d := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    push_cast
    linarith
  -- the sum as the cardinality times the average
  have e1 : ENNReal.ofReal (∑ x ∈ latticeCube z ℓ, m x * h x ^ 2) =
      ((latticeCube z ℓ).card : ENNReal) *
        avg (latticeCube z ℓ) (fun x => ENNReal.ofReal (m x * h x ^ 2)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun x _ => mul_nonneg (hm x) (sq_nonneg _), avg,
      ← mul_assoc, ENNReal.mul_inv_cancel (by exact_mod_cast hcard) (ENNReal.natCast_ne_top _),
      one_mul]
  rw [e1]
  refine mul_le_mul_right ?_ _
  -- the local corrector inequality
  have h1 := hC c hc m hm z ℓ hℓ h hh
  set a := localNorm (2 * d) (latticeCube z ℓ) (fun x => ENNReal.ofReal (m x)) with ha
  set b := localNorm (2 * d) (latticeCube z ℓ) (nuField c) with hb
  set ê : ℝ := ((ℓ : ℝ) ^ d)⁻¹ * ∑ e ∈ edgesOf z ℓ, faceWeight z ℓ e * c e with hê
  have hê0 : 0 ≤ ê := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun e _ => ?_)
    exact mul_nonneg (faceWeight_nonneg z ℓ e) (hc e).le
  have hCℓ : 0 ≤ C * (ℓ : ℝ) ^ 2 := by positivity
  have h2 : ENNReal.ofReal (cubeEnergy c z ℓ h) ≤ ENNReal.ofReal ε * ENNReal.ofReal ê := by
    rw [← ENNReal.ofReal_mul hε]
    exact ENNReal.ofReal_le_ofReal
      (hen.trans (cubeEnergy_affine_le_mul_weighted_mean c hc z ℓ p ε hp))
  have h3 : a * b * ENNReal.ofReal ê ≤ a ^ 3 + b ^ 3 + ENNReal.ofReal ê ^ 3 :=
    mul_mul_le_pow_three_add_pow_three_add_pow_three _ _ _
  have h4 : a ^ 3 ≤ 1 + avg (latticeCube z ℓ) (fun x => ENNReal.ofReal (m x) ^ (2 * d : ℝ)) :=
    localNorm_pow_le_one_add_avg 3 three_pos hp3 _ _
  have h5 : b ^ 3 ≤ 1 + avg (latticeCube z ℓ) (fun x => nuField c x ^ (2 * d : ℝ)) :=
    localNorm_pow_le_one_add_avg 3 three_pos hp3 _ _
  have h6 : ENNReal.ofReal ê ^ 3 ≤ ENNReal.ofReal ((d : ℝ) ^ 2 * (((ℓ : ℝ) ^ d)⁻¹ *
      ∑ e ∈ edgesOf z ℓ, faceWeight z ℓ e * (1 + c e ^ (2 * d)))) := by
    rw [← ENNReal.ofReal_pow hê0]
    refine ENNReal.ofReal_le_ofReal
      ((cubeMean_pow_le c (fun e => (hc e).le) z hℓ (n := 3) (by norm_num)).trans ?_)
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun e _ => ?_) (by positivity)) (by positivity)
    exact mul_le_mul_of_nonneg_left (pow_three_le_one_add_pow (hc e) (by omega))
      (faceWeight_nonneg z ℓ e)
  calc avg (latticeCube z ℓ) (fun x => ENNReal.ofReal (m x * h x ^ 2))
      ≤ ENNReal.ofReal (C * (ℓ : ℝ) ^ 2) * a * b * ENNReal.ofReal (cubeEnergy c z ℓ h) := h1
    _ ≤ ENNReal.ofReal (C * (ℓ : ℝ) ^ 2) * a * b * (ENNReal.ofReal ε * ENNReal.ofReal ê) := by
        gcongr
    _ = ENNReal.ofReal (C * (ℓ : ℝ) ^ 2 * ε) * (a * b * ENNReal.ofReal ê) := by
        rw [ENNReal.ofReal_mul hCℓ]
        ring
    _ ≤ ENNReal.ofReal (C * (ℓ : ℝ) ^ 2 * ε) * tileMajorant c m z ℓ := by
        refine mul_le_mul_right (h3.trans ?_) _
        unfold tileMajorant
        gcongr

/-- `ofReal` of a nonnegative `2d`-th power is the `ℝ≥0∞` real power. -/
private theorem ofReal_pow_two_mul_eq_rpow {y : ℝ} (hy : 0 ≤ y) :
    ENNReal.ofReal (y ^ (2 * d)) = ENNReal.ofReal y ^ (2 * d : ℝ) := by
  rw [ENNReal.ofReal_pow hy, ← ENNReal.rpow_natCast]
  norm_num

/-- **The expectation of `1 + c_e^{2d}`** is at most `1 + M^{2d}`. -/
private theorem lintegral_ofReal_one_add_pow_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (c : Ω → Edge d → ℝ) (hc : ∀ ω e, 0 < c ω e) {M : ℝ} (hM : 0 ≤ M)
    (hmom : MomentBound μ c M (2 * d)) (e : Edge d) :
    ∫⁻ ω, ENNReal.ofReal (1 + c ω e ^ (2 * d)) ∂μ ≤ ENNReal.ofReal (1 + M ^ (2 * d)) := by
  have h1 : ∀ ω, ENNReal.ofReal (1 + c ω e ^ (2 * d)) =
      1 + ENNReal.ofReal (c ω e) ^ (2 * d : ℝ) := fun ω => by
    rw [ENNReal.ofReal_add zero_le_one (by have := hc ω e; positivity), ENNReal.ofReal_one,
      ofReal_pow_two_mul_eq_rpow (hc ω e).le]
  simp only [h1]
  rw [lintegral_add_left (f := fun _ => (1 : ENNReal)) measurable_const, lintegral_const,
    measure_univ, mul_one, ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
    ofReal_pow_two_mul_eq_rpow hM]
  gcongr
  exact (hmom e).1

/-- **The expected conductance term of the tile majorant**:
`E d² ℓ^{−d} Σ_{e ⊂ □} w_□(e) (1 + c_e^{2d}) ≤ d³ (1 + M^{2d})`, since the face weights add up to
`d ℓ^d`. -/
private theorem lintegral_ofReal_weighted_one_add_pow_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (c : Ω → Edge d → ℝ) (hc : ∀ ω e, 0 < c ω e)
    (hcm : ∀ e, Measurable fun ω => c ω e) {M : ℝ} (hM : 0 ≤ M)
    (hmom : MomentBound μ c M (2 * d)) (z : Site d) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hd : 1 ≤ d) :
    ∫⁻ ω, ENNReal.ofReal ((d : ℝ) ^ 2 * (((ℓ : ℝ) ^ d)⁻¹ *
        ∑ e ∈ edgesOf z ℓ, faceWeight z ℓ e * (1 + c ω e ^ (2 * d)))) ∂μ ≤
      ENNReal.ofReal ((d : ℝ) ^ 3 * (1 + M ^ (2 * d))) := by
  have hℓd : (0 : ℝ) < (ℓ : ℝ) ^ d := by
    have : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
    positivity
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hf0 : ∀ (e : Edge d) ω, 0 ≤ faceWeight z ℓ e * (1 + c ω e ^ (2 * d)) := fun e ω =>
    mul_nonneg (faceWeight_nonneg z ℓ e) (by have := hc ω e; positivity)
  have hfm : ∀ e : Edge d, Measurable fun ω => faceWeight z ℓ e * (1 + c ω e ^ (2 * d)) :=
    fun e => measurable_const.mul (measurable_const.add ((hcm e).pow_const _))
  simp_rw [ENNReal.ofReal_mul (sq_nonneg (d : ℝ)), ENNReal.ofReal_mul (inv_nonneg.2 hℓd.le)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_ofReal_finset_sum_eq μ (edgesOf z ℓ)
      (fun e ω => faceWeight z ℓ e * (1 + c ω e ^ (2 * d))) (fun e _ => hf0 e)
      (fun e _ => hfm e)]
  have hedge : ∀ e : Edge d, ∫⁻ ω, ENNReal.ofReal (faceWeight z ℓ e * (1 + c ω e ^ (2 * d))) ∂μ ≤
      ENNReal.ofReal (faceWeight z ℓ e * (1 + M ^ (2 * d))) := fun e => by
    simp_rw [ENNReal.ofReal_mul (faceWeight_nonneg z ℓ e)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul_right (lintegral_ofReal_one_add_pow_le μ c hc hM hmom e) _
  calc ENNReal.ofReal ((d : ℝ) ^ 2) * (ENNReal.ofReal (((ℓ : ℝ) ^ d)⁻¹) *
        ∑ e ∈ edgesOf z ℓ, ∫⁻ ω, ENNReal.ofReal (faceWeight z ℓ e * (1 + c ω e ^ (2 * d))) ∂μ)
      ≤ ENNReal.ofReal ((d : ℝ) ^ 2) * (ENNReal.ofReal (((ℓ : ℝ) ^ d)⁻¹) *
        ∑ e ∈ edgesOf z ℓ, ENNReal.ofReal (faceWeight z ℓ e * (1 + M ^ (2 * d)))) := by
        gcongr with e he
        exact hedge e
    _ = ENNReal.ofReal ((d : ℝ) ^ 2 * (((ℓ : ℝ) ^ d)⁻¹ *
          ∑ e ∈ edgesOf z ℓ, faceWeight z ℓ e * (1 + M ^ (2 * d)))) := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun e _ =>
            mul_nonneg (faceWeight_nonneg z ℓ e) (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    _ = _ := by
        rw [← Finset.sum_mul, sum_edgesOf_faceWeight_eq z hℓ]
        congr 1
        field_simp

/-- The conductance term `d² ℓ^{−d} Σ_{e ⊂ □} w_□(e) (1 + c_e^{2d})` of the tile majorant is
measurable in the environment. -/
private theorem measurable_ofReal_weighted_one_add_pow {Ω : Type*} [MeasurableSpace Ω]
    (c : Ω → Edge d → ℝ) (hcm : ∀ e, Measurable fun ω => c ω e) (z : Site d) (ℓ : ℕ) :
    Measurable fun ω => ENNReal.ofReal ((d : ℝ) ^ 2 * (((ℓ : ℝ) ^ d)⁻¹ *
      ∑ e ∈ edgesOf z ℓ, faceWeight z ℓ e * (1 + c ω e ^ (2 * d)))) := by
  refine Measurable.ennreal_ofReal (measurable_const.mul (measurable_const.mul ?_))
  exact Finset.measurable_sum _ fun e _ =>
    measurable_const.mul (measurable_const.add ((hcm e).pow_const _))

/-- The tile majorant is measurable in the environment. -/
theorem measurable_tileMajorant {Ω : Type*} [MeasurableSpace Ω] (c : Ω → Edge d → ℝ)
    (hcm : ∀ e, Measurable fun ω => c ω e) (m : Ω → Site d → ℝ)
    (hmm : ∀ x, Measurable fun ω => m ω x) (z : Site d) (ℓ : ℕ) :
    Measurable fun ω => tileMajorant (c ω) (m ω) z ℓ := by
  unfold tileMajorant
  exact ((measurable_const.add (measurable_tile_avg_ofReal_rpow m hmm z ℓ)).add
    (measurable_const.add (measurable_tile_avg_nuField_rpow c hcm z ℓ))).add
    (measurable_ofReal_weighted_one_add_pow c hcm z ℓ)

/-- **The expected tile majorant**: there is `C(d)` such that, under the moment bounds
`E m^{2d} ≤ M^{2d}`, `E c^{±2d} ≤ M^{2d}` with `M ≥ 1`, `E tileMajorant ≤ C M^{2d}`. -/
theorem exists_lintegral_tileMajorant_le (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (c : Ω → Edge d → ℝ), (∀ ω e, 0 < c ω e) → (∀ e, Measurable fun ω => c ω e) →
      ∀ (m : Ω → Site d → ℝ), (∀ x, Measurable fun ω => m ω x) →
      ∀ M : ℝ, 1 ≤ M → MomentBound μ c M (2 * d) →
      (∀ x, ∫⁻ ω, ENNReal.ofReal (m ω x) ^ (2 * d : ℝ) ∂μ ≤ ENNReal.ofReal M ^ (2 * d : ℝ)) →
      ∀ (z : Site d) (ℓ : ℕ), 1 ≤ ℓ →
        ∫⁻ ω, tileMajorant (c ω) (m ω) z ℓ ∂μ ≤ ENNReal.ofReal (C * M ^ (2 * d)) := by
  have hp1 : (1 : ℝ) ≤ 2 * d := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  obtain ⟨Cν, hCν0, hCν⟩ : ∃ Cν : ℝ, 0 ≤ Cν ∧ ∀ A : ENNReal,
      ENNReal.ofReal ((2 * (d : ℝ)) ^ ((2 * d : ℝ) - 1)) * ((d : ENNReal) * (A + A)) =
        ENNReal.ofReal Cν * A := by
    refine ⟨(2 * (d : ℝ)) ^ ((2 * d : ℝ) - 1) * (2 * d), by positivity, fun A => ?_⟩
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num)]
    simp only [ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
    ring
  refine ⟨3 + Cν + 2 * (d : ℝ) ^ 3, by positivity, ?_⟩
  intro Ω _ μ _ c hc hcm m hmm M hM hmom hm z ℓ hℓ
  have hM0 : 0 ≤ M := by linarith
  have hcard : (latticeCube z ℓ).card ≠ 0 := by
    rw [latticeCube, card_qbox]
    positivity
  set N : ℝ := M ^ (2 * d) with hN
  have hN1 : 1 ≤ N := one_le_pow₀ hM
  have hNe : ENNReal.ofReal M ^ (2 * d : ℝ) = ENNReal.ofReal N :=
    (ofReal_pow_two_mul_eq_rpow hM0).symm
  have h1 : ∫⁻ ω, avg (latticeCube z ℓ) (fun x => ENNReal.ofReal (m ω x) ^ (2 * d : ℝ)) ∂μ ≤
      ENNReal.ofReal N := by
    rw [← hNe]
    exact lintegral_avg_le μ _ hcard _ (fun x => ((hmm x).ennreal_ofReal).pow_const _)
      fun x _ => hm x
  have h2 : ∫⁻ ω, avg (latticeCube z ℓ) (fun x => nuField (c ω) x ^ (2 * d : ℝ)) ∂μ ≤
      ENNReal.ofReal Cν * ENNReal.ofReal N := by
    rw [← hCν, ← hNe]
    refine lintegral_avg_le μ _ hcard (fun x ω => nuField (c ω) x ^ (2 * d : ℝ))
      (fun x => measurable_nuField_rpow c hcm x _) fun x _ => ?_
    exact (lintegral_mono fun ω => nuField_rpow_le (c ω) x hp1).trans
      (lintegral_nu_majorant_le μ c hcm (fun e => (hmom e).2) _ x)
  have h3 := lintegral_ofReal_weighted_one_add_pow_le μ c hc hcm hM0 hmom z hℓ (by omega)
  have hsplit : ∀ (A B Z : Ω → ENNReal), Measurable A → Measurable B → Measurable Z →
      ∫⁻ ω, ((1 + A ω) + (1 + B ω)) + Z ω ∂μ =
        (1 + ∫⁻ ω, A ω ∂μ) + (1 + ∫⁻ ω, B ω ∂μ) + ∫⁻ ω, Z ω ∂μ := by
    intro A B Z hA hB hZ
    rw [lintegral_add_right _ hZ,
      lintegral_add_left (show Measurable fun ω => 1 + A ω from measurable_const.add hA),
      lintegral_add_left (f := fun _ => (1 : ENNReal)) measurable_const,
      lintegral_add_left (f := fun _ => (1 : ENNReal)) measurable_const, lintegral_const,
      measure_univ, mul_one]
  unfold tileMajorant
  rw [hsplit _ _ _ (measurable_tile_avg_ofReal_rpow m hmm z ℓ)
    (measurable_tile_avg_nuField_rpow c hcm z ℓ) (measurable_ofReal_weighted_one_add_pow c hcm z ℓ)]
  calc 1 + ∫⁻ ω, avg (latticeCube z ℓ) (fun x => ENNReal.ofReal (m ω x) ^ (2 * d : ℝ)) ∂μ +
        (1 + ∫⁻ ω, avg (latticeCube z ℓ) (fun x => nuField (c ω) x ^ (2 * d : ℝ)) ∂μ) +
        ∫⁻ ω, ENNReal.ofReal ((d : ℝ) ^ 2 * (((ℓ : ℝ) ^ d)⁻¹ *
          ∑ e ∈ edgesOf z ℓ, faceWeight z ℓ e * (1 + c ω e ^ (2 * d)))) ∂μ
      ≤ (1 + ENNReal.ofReal N) + (1 + ENNReal.ofReal Cν * ENNReal.ofReal N) +
        ENNReal.ofReal ((d : ℝ) ^ 3 * (1 + N)) := by gcongr
    _ = ENNReal.ofReal ((1 + N) + (1 + Cν * N) + (d : ℝ) ^ 3 * (1 + N)) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add zero_le_one (by positivity),
          ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
          ENNReal.ofReal_mul hCν0]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hd3 : 0 ≤ (d : ℝ) ^ 3 := by positivity
        nlinarith [mul_nonneg hd3 (sub_nonneg.2 hN1), mul_nonneg hCν0 (sub_nonneg.2 hN1)]

end LatticeHC

end
