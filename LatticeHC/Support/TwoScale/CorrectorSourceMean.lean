import LatticeHC.Support.TwoScale.AvgMoment
import LatticeHC.Support.TwoScale.CorrectorSource
import LatticeHC.Support.TwoScale.GapMean

/-!
# The expected corrector part of the source pairing

The bound `E |L^{−d} Σ_{x ∈ box} m F (φ − ū)| ≤ C M^{2d} B K₁ r/L` (`e:local-corrector`), from
the pointwise tile bound, `ℰ_□(ξ·x) ≤ |ξ|² ê`, a four-factor AM–GM inequality and moments of
order `2d`. This module has the part specific to the corrector: the mean conductance of a cube and
its second-moment bound, the tile majorant `correctorTileMajorant` with the pointwise bound of the
tile factor, the measurability and expectation of the majorant, the tile counts, and the final
bound. The generic lemmas on averages, local norms and `ν` that it uses are in `AvgMoment`.
-/

open LatticeProb MeasureTheory
open scoped ENNReal NNReal

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- The mean conductance `r^{-d} Σ_{e ⊂ □} w_□(e) c_e` of a lattice cube `□ = z + {0, …, r}^d`. -/
def cubeMeanConductance (c : Edge d → ℝ) (z : Site d) (r : ℕ) : ℝ :=
  ((r : ℝ) ^ d)⁻¹ * ∑ e ∈ edgesOf z r, faceWeight z r e * c e

/-- The energy of an affine function whose slope has coordinates at most `κ` in absolute value is
at most `κ²` times the mean conductance. -/
theorem cubeEnergy_affine_le {c : Edge d → ℝ} (hc : ∀ e, 0 < c e) (z : Site d) (r : ℕ)
    (ξ : Fin d → ℝ) {κ : ℝ} (hξ : ∀ j, |ξ j| ≤ κ) :
    cubeEnergy c z r (affine ξ) ≤ κ ^ 2 * cubeMeanConductance c z r :=
  cubeEnergy_affine_le_mul_weighted_mean c hc z r ξ (κ ^ 2) fun j =>
    sq_le_sq' (abs_le.1 (hξ j)).1 (abs_le.1 (hξ j)).2

/-- **Second-moment bound for the mean conductance**: for `r ≥ 1` and `q ≥ 2`,
`(r^{-d} Σ_{e ⊂ □} w c)² ≤ d r^{-d} Σ_{e ⊂ □} w (1 + c^q)`, in `ℝ≥0∞`. -/
theorem ofReal_cubeMeanConductance_sq_le {c : Edge d → ℝ} (hc : ∀ e, 0 < c e) (z : Site d)
    {r : ℕ} (hr : 1 ≤ r) {q : ℝ} (hq : 2 ≤ q) :
    ENNReal.ofReal (cubeMeanConductance c z r) ^ 2 ≤
      ENNReal.ofReal ((d : ℝ) * ((r : ℝ) ^ d)⁻¹) * ∑ e ∈ edgesOf z r,
        ENNReal.ofReal (faceWeight z r e) * (1 + ENNReal.ofReal (c e) ^ q) := by
  have hr0 : (0 : ℝ) < (r : ℝ) ^ d := by positivity
  have hw : ∀ e, 0 ≤ faceWeight z r e := faceWeight_nonneg z r
  have hreal : cubeMeanConductance c z r ^ 2 ≤
      (d : ℝ) * ((r : ℝ) ^ d)⁻¹ * ∑ e ∈ edgesOf z r, faceWeight z r e * c e ^ 2 := by
    have h := cubeMean_pow_le c (fun e => (hc e).le) z hr (n := 2) (by norm_num)
    simpa only [cubeMeanConductance, Nat.add_one_sub_one, pow_one, mul_assoc] using h
  have hcm0 : 0 ≤ cubeMeanConductance c z r :=
    mul_nonneg (inv_nonneg.2 hr0.le)
      (Finset.sum_nonneg fun e _ => mul_nonneg (hw e) (hc e).le)
  rw [← ENNReal.ofReal_pow hcm0]
  refine (ENNReal.ofReal_le_ofReal hreal).trans ?_
  rw [ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg d) (inv_nonneg.2 hr0.le)),
    ENNReal.ofReal_sum_of_nonneg fun e _ => mul_nonneg (hw e) (sq_nonneg _)]
  refine mul_le_mul_right (Finset.sum_le_sum fun e _ => ?_) _
  rw [ENNReal.ofReal_mul (hw e), ENNReal.ofReal_pow (hc e).le]
  exact mul_le_mul_right (sq_le_one_add_rpow hq) _

/-- For `C, r, κ ≥ 0` and `E ≤ κ² ĉ`,
`a^{1/2} (C r² b n E)^{1/2} ≤ √C r κ (a² + b² + n² + ĉ²)` in `ℝ≥0∞`, where the real quantities
`C r²`, `E`, `ĉ` and `√C r κ` enter through `ofReal`. -/
theorem rpow_half_mul_tile_le {a b n : ℝ≥0∞} {C r κ E ĉ : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hκ : 0 ≤ κ) (hE : E ≤ κ ^ 2 * ĉ) :
    a ^ (1 / 2 : ℝ) * (ENNReal.ofReal (C * r ^ 2) * b * n * ENNReal.ofReal E) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (Real.sqrt C * r * κ) *
        (a ^ 2 + b ^ 2 + n ^ 2 + ENNReal.ofReal ĉ ^ 2) := by
  have hK : 0 ≤ C * r ^ 2 * κ ^ 2 := by positivity
  have e1 : ENNReal.ofReal (C * r ^ 2 * κ ^ 2) =
      ENNReal.ofReal (C * r ^ 2) * ENNReal.ofReal (κ ^ 2) :=
    ENNReal.ofReal_mul (by positivity)
  have e2 : ENNReal.ofReal (κ ^ 2 * ĉ) = ENNReal.ofReal (κ ^ 2) * ENNReal.ofReal ĉ :=
    ENNReal.ofReal_mul (sq_nonneg κ)
  have h1 : ENNReal.ofReal (C * r ^ 2) * b * n * ENNReal.ofReal E ≤
      ENNReal.ofReal (C * r ^ 2 * κ ^ 2) * (b * n * ENNReal.ofReal ĉ) := by
    calc ENNReal.ofReal (C * r ^ 2) * b * n * ENNReal.ofReal E
        ≤ ENNReal.ofReal (C * r ^ 2) * b * n * ENNReal.ofReal (κ ^ 2 * ĉ) := by
          gcongr
      _ = ENNReal.ofReal (C * r ^ 2 * κ ^ 2) * (b * n * ENNReal.ofReal ĉ) := by
          rw [e1, e2]
          ring
  have h2 : ENNReal.ofReal (C * r ^ 2 * κ ^ 2) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (Real.sqrt C * r * κ) := by
    rw [ENNReal.ofReal_rpow_of_nonneg hK (by norm_num), ← Real.sqrt_eq_rpow]
    congr 1
    have : C * r ^ 2 * κ ^ 2 = C * (r * κ) ^ 2 := by ring
    rw [this, Real.sqrt_mul hC, Real.sqrt_sq (mul_nonneg hr hκ), mul_assoc]
  have h3 : (a * b * n * ENNReal.ofReal ĉ) ^ (1 / 2 : ℝ) =
      a ^ (1 / 2 : ℝ) * (b * n * ENNReal.ofReal ĉ) ^ (1 / 2 : ℝ) := by
    rw [mul_assoc a b n, mul_assoc a (b * n), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  calc a ^ (1 / 2 : ℝ) * (ENNReal.ofReal (C * r ^ 2) * b * n * ENNReal.ofReal E) ^ (1 / 2 : ℝ)
      ≤ a ^ (1 / 2 : ℝ) * (ENNReal.ofReal (C * r ^ 2 * κ ^ 2) *
          (b * n * ENNReal.ofReal ĉ)) ^ (1 / 2 : ℝ) := by
        gcongr
    _ = ENNReal.ofReal (Real.sqrt C * r * κ) * (a * b * n * ENNReal.ofReal ĉ) ^ (1 / 2 : ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), h2, h3]
        ring
    _ ≤ _ := by
        gcongr
        exact rpow_half_mul_le_add_sq _ _ _ _

/-- The majorant of the tile factor of the corrector part of the source pairing: the sum of
`2(1 + avg m^{2d})`, which bounds `a² + b²` for `a = avg m` and `b = ‖m‖_{2d}`;
`1 + avg (2d)^{2d−1} Σ_{y ∼ x} c_{xy}^{−2d}`, which bounds `ν²` by the power mean of `ν^{2d}`;
and `d r^{-d} Σ_{e ⊂ □} w (1 + c^{2d})`, which bounds `ê²`. -/
def correctorTileMajorant (c : Edge d → ℝ) (m : Site d → ℝ) (z : Site d) (r : ℕ) : ℝ≥0∞ :=
  2 * (1 + avg (latticeCube z r) (fun x => ENNReal.ofReal (m x) ^ (2 * d : ℝ))) +
    (1 + avg (latticeCube z r) (fun x =>
      ENNReal.ofReal ((2 * (d : ℝ)) ^ ((2 * d : ℝ) - 1)) *
        ∑ j : Fin d, (ENNReal.ofReal (c (x, j)) ^ (-(2 * d : ℝ)) +
          ENNReal.ofReal (c (x - unit j, j)) ^ (-(2 * d : ℝ))))) +
    ENNReal.ofReal ((d : ℝ) * ((r : ℝ) ^ d)⁻¹) * ∑ e ∈ edgesOf z r,
      ENNReal.ofReal (faceWeight z r e) * (1 + ENNReal.ofReal (c e) ^ (2 * d : ℝ))

/-- **The tile factor of the corrector part of the source pairing, pointwise**: for `d ≥ 1`,
`(avg m)^{1/2} (C r² ‖m‖_{2d} ‖ν‖_{2d} ℰ_□(ξ·x))^{1/2} ≤ √C r κ ·` the majorant, when `C, κ ≥ 0`,
`r ≥ 1` and `|ξ_j| ≤ κ`. -/
theorem corrector_tile_factor_le (hd : 1 ≤ d) {C : ℝ} (hC : 0 ≤ C) {c : Edge d → ℝ}
    (hc : ∀ e, 0 < c e) (m : Site d → ℝ) (z : Site d) {r : ℕ} (hr : 1 ≤ r) (ξ : Fin d → ℝ)
    {κ : ℝ} (hκ : 0 ≤ κ) (hξ : ∀ j, |ξ j| ≤ κ) :
    avg (latticeCube z r) (fun x => ENNReal.ofReal (m x)) ^ (1 / 2 : ℝ) *
      (ENNReal.ofReal (C * (r : ℝ) ^ 2) *
        localNorm (2 * d) (latticeCube z r) (fun x => ENNReal.ofReal (m x)) *
        localNorm (2 * d) (latticeCube z r) (nuField c) *
        ENNReal.ofReal (cubeEnergy c z r (affine ξ))) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (Real.sqrt C * r * κ) * correctorTileMajorant c m z r := by
  have hQ : (latticeCube z r).card ≠ 0 := by
    rw [latticeCube, card_qbox]
    positivity
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hq : 2 ≤ (2 * d : ℝ) := by linarith
  refine (rpow_half_mul_tile_le hC (Nat.cast_nonneg r) hκ
    (cubeEnergy_affine_le hc z r ξ hξ)).trans (mul_le_mul_right ?_ _)
  have ha : avg (latticeCube z r) (fun x => ENNReal.ofReal (m x)) ≤
      localNorm (2 * d) (latticeCube z r) (fun x => ENNReal.ofReal (m x)) := by
    have := localNorm_le_localNorm_of_le (p := 1) (q := 2 * d) one_pos (by linarith) hQ
      (fun x => ENNReal.ofReal (m x))
    simpa [localNorm, ENNReal.rpow_one] using this
  have hq2 : ((2 : ℕ) : ℝ) ≤ 2 * d := by simpa using hq
  have hb := localNorm_pow_le_one_add_avg 2 two_pos hq2 (latticeCube z r)
    (fun x => ENNReal.ofReal (m x))
  have hn : localNorm (2 * d) (latticeCube z r) (nuField c) ^ 2 ≤ 1 + avg (latticeCube z r)
      (fun x => ENNReal.ofReal ((2 * (d : ℝ)) ^ ((2 * d : ℝ) - 1)) *
        ∑ j : Fin d, (ENNReal.ofReal (c (x, j)) ^ (-(2 * d : ℝ)) +
          ENNReal.ofReal (c (x - unit j, j)) ^ (-(2 * d : ℝ)))) :=
    (localNorm_pow_le_one_add_avg 2 two_pos hq2 (latticeCube z r) (nuField c)).trans
      (add_le_add_right (avg_mono _ fun x => nuField_rpow_le c x (by linarith)) _)
  have hē := ofReal_cubeMeanConductance_sq_le hc z hr hq
  unfold correctorTileMajorant
  calc _ ≤ (1 + avg (latticeCube z r) (fun x => ENNReal.ofReal (m x) ^ (2 * d : ℝ))) +
        (1 + avg (latticeCube z r) (fun x => ENNReal.ofReal (m x) ^ (2 * d : ℝ))) +
        (1 + avg (latticeCube z r) (fun x =>
          ENNReal.ofReal ((2 * (d : ℝ)) ^ ((2 * d : ℝ) - 1)) *
            ∑ j : Fin d, (ENNReal.ofReal (c (x, j)) ^ (-(2 * d : ℝ)) +
              ENNReal.ofReal (c (x - unit j, j)) ^ (-(2 * d : ℝ))))) +
        ENNReal.ofReal ((d : ℝ) * ((r : ℝ) ^ d)⁻¹) * ∑ e ∈ edgesOf z r,
          ENNReal.ofReal (faceWeight z r e) * (1 + ENNReal.ofReal (c e) ^ (2 * d : ℝ)) := by
        gcongr
        · exact pow_le_pow_left' ha 2 |>.trans hb
  _ = _ := by
        rw [← two_mul (1 + avg (latticeCube z r) (fun x => ENNReal.ofReal (m x) ^ (2 * d : ℝ)))]

/-- If `E c_e^q ≤ A` for every edge `e` and `r ≥ 1`, then
`E[d r^{-d} Σ_{e ⊂ □} w (1 + c^q)] ≤ d² (1 + A)` for a probability measure, in `ℝ≥0∞`. -/
theorem lintegral_cube_mean_majorant_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (c : Ω → Edge d → ℝ) (hcm : ∀ e, Measurable fun ω => c ω e)
    {q : ℝ} {A : ℝ≥0∞} (hA : ∀ e, ∫⁻ ω, ENNReal.ofReal (c ω e) ^ q ∂μ ≤ A) (z : Site d) {r : ℕ}
    (hr : 1 ≤ r) :
    ∫⁻ ω, ENNReal.ofReal ((d : ℝ) * ((r : ℝ) ^ d)⁻¹) * ∑ e ∈ edgesOf z r,
        ENNReal.ofReal (faceWeight z r e) * (1 + ENNReal.ofReal (c ω e) ^ q) ∂μ ≤
      ENNReal.ofReal ((d : ℝ) ^ 2) * (1 + A) := by
  have hmeas : ∀ e, Measurable fun ω => ENNReal.ofReal (c ω e) ^ q := fun e =>
    (hcm e).ennreal_ofReal.pow_const _
  have hmeas' : ∀ e, Measurable fun ω => 1 + ENNReal.ofReal (c ω e) ^ q := fun e =>
    measurable_const.add (hmeas e)
  have hr0 : (0 : ℝ) < (r : ℝ) ^ d := by positivity
  rw [lintegral_const_mul _ (Finset.measurable_sum _ fun e _ => (hmeas' e).const_mul _),
    lintegral_finsetSum _ fun e _ => (hmeas' e).const_mul _]
  have h1 : ∀ e ∈ edgesOf z r, ∫⁻ ω, ENNReal.ofReal (faceWeight z r e) *
      (1 + ENNReal.ofReal (c ω e) ^ q) ∂μ ≤ ENNReal.ofReal (faceWeight z r e) * (1 + A) := by
    intro e _
    rw [lintegral_const_mul _ (hmeas' e), lintegral_add_left measurable_const, lintegral_const,
      measure_univ, mul_one]
    exact mul_le_mul_right (add_le_add_right (hA e) _) _
  calc ENNReal.ofReal ((d : ℝ) * ((r : ℝ) ^ d)⁻¹) * ∑ e ∈ edgesOf z r, ∫⁻ ω,
        ENNReal.ofReal (faceWeight z r e) * (1 + ENNReal.ofReal (c ω e) ^ q) ∂μ
      ≤ ENNReal.ofReal ((d : ℝ) * ((r : ℝ) ^ d)⁻¹) *
          ∑ e ∈ edgesOf z r, ENNReal.ofReal (faceWeight z r e) * (1 + A) :=
        mul_le_mul_right (Finset.sum_le_sum h1) _
    _ = ENNReal.ofReal ((d : ℝ) * ((r : ℝ) ^ d)⁻¹) *
          (ENNReal.ofReal (∑ e ∈ edgesOf z r, faceWeight z r e) * (1 + A)) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun e _ => faceWeight_nonneg z r e, Finset.sum_mul]
    _ = ENNReal.ofReal ((d : ℝ) ^ 2) * (1 + A) := by
        rw [sum_edgesOf_faceWeight_eq z hr, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        field_simp

/-- The `ν` term `K Σ_{y ∼ x} c_{xy}^{−2d}` of the corrector tile majorant at one site is measurable
in the environment. -/
theorem measurable_corrector_nu_term {Ω : Type*} [MeasurableSpace Ω] (c : Ω → Edge d → ℝ)
    (hcm : ∀ e, Measurable fun ω => c ω e) (x : Site d) :
    Measurable fun ω => ENNReal.ofReal ((2 * (d : ℝ)) ^ ((2 * d : ℝ) - 1)) *
      ∑ j : Fin d, (ENNReal.ofReal (c ω (x, j)) ^ (-(2 * d : ℝ)) +
        ENNReal.ofReal (c ω (x - unit j, j)) ^ (-(2 * d : ℝ))) := by
  have hmeas : ∀ e, Measurable fun ω => ENNReal.ofReal (c ω e) ^ (-(2 * d : ℝ)) := fun e =>
    (hcm e).ennreal_ofReal.pow_const _
  exact measurable_const.mul (Finset.measurable_sum _ fun j _ => (hmeas _).add (hmeas _))

/-- The `ν` summand `1 +` the tile average of `K Σ_{y ∼ x} c_{xy}^{−2d}` of the corrector tile
majorant is measurable in the environment. -/
theorem measurable_corrector_one_add_avg_nu {Ω : Type*} [MeasurableSpace Ω]
    (c : Ω → Edge d → ℝ) (hcm : ∀ e, Measurable fun ω => c ω e) (z : Site d) (r : ℕ) :
    Measurable fun ω => 1 + avg (latticeCube z r) (fun x => ENNReal.ofReal
      ((2 * (d : ℝ)) ^ ((2 * d : ℝ) - 1)) * ∑ j : Fin d,
        (ENNReal.ofReal (c ω (x, j)) ^ (-(2 * d : ℝ)) +
          ENNReal.ofReal (c ω (x - unit j, j)) ^ (-(2 * d : ℝ)))) :=
  measurable_const.add (measurable_avg _ _ (measurable_corrector_nu_term c hcm))

/-- The mean-conductance summand `d r^{−d} Σ_{e ⊂ □} w (1 + c^{2d})` of the corrector tile
majorant is measurable in the environment. -/
theorem measurable_corrector_cube_mean {Ω : Type*} [MeasurableSpace Ω] (c : Ω → Edge d → ℝ)
    (hcm : ∀ e, Measurable fun ω => c ω e) (z : Site d) (r : ℕ) :
    Measurable fun ω => ENNReal.ofReal ((d : ℝ) * ((r : ℝ) ^ d)⁻¹) *
      ∑ e ∈ edgesOf z r, ENNReal.ofReal (faceWeight z r e) *
        (1 + ENNReal.ofReal (c ω e) ^ (2 * d : ℝ)) :=
  measurable_const.mul (Finset.measurable_sum _ fun e _ =>
    (measurable_const.add ((hcm e).ennreal_ofReal.pow_const _)).const_mul _)

/-- `correctorTileMajorant (c ω) (m ω) z r` is a measurable function of the environment `ω`
when `c` and `m` are. -/
theorem measurable_correctorTileMajorant {Ω : Type*} [MeasurableSpace Ω] (c : Ω → Edge d → ℝ)
    (hcm : ∀ e, Measurable fun ω => c ω e) (m : Ω → Site d → ℝ)
    (hmm : ∀ x, Measurable fun ω => m ω x) (z : Site d) (r : ℕ) :
    Measurable fun ω => correctorTileMajorant (c ω) (m ω) z r := by
  unfold correctorTileMajorant
  exact ((measurable_const.mul (measurable_const.add
    (measurable_tile_avg_ofReal_rpow m hmm z r))).add
    (measurable_corrector_one_add_avg_nu c hcm z r)).add (measurable_corrector_cube_mean c hcm z r)

/-- **The expected tile majorant**: for `d ≥ 1`, `M ≥ 1`, `E c^{±2d} ≤ M^{2d}` and
`E m^{2d} ≤ M^{2d}`, the majorant of the tile factor has expectation at most `C₁ M^{2d}` with
`C₁ = 5 + 2d (2d)^{2d−1} + 2d²`. -/
theorem lintegral_correctorTileMajorant_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hd : 1 ≤ d) (c : Ω → Edge d → ℝ)
    (hcm : ∀ e, Measurable fun ω => c ω e) (m : Ω → Site d → ℝ)
    (hmm : ∀ x, Measurable fun ω => m ω x) {M : ℝ} (hM : 1 ≤ M)
    (hmom : MomentBound μ c M (2 * d))
    (hmM : ∀ x, ∫⁻ ω, ENNReal.ofReal (m ω x) ^ (2 * d : ℝ) ∂μ ≤ ENNReal.ofReal M ^ (2 * d : ℝ))
    (z : Site d) {r : ℕ} (hr : 1 ≤ r) :
    ∫⁻ ω, correctorTileMajorant (c ω) (m ω) z r ∂μ ≤
      ENNReal.ofReal ((5 + 2 * d * (2 * (d : ℝ)) ^ ((2 * d : ℝ) - 1) + 2 * (d : ℝ) ^ 2) *
        M ^ (2 * d)) := by
  have hQ : (latticeCube z r).card ≠ 0 := by
    rw [latticeCube, card_qbox]
    positivity
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hM0 : 0 ≤ M := by linarith
  have hMq : 1 ≤ ENNReal.ofReal M ^ (2 * d : ℝ) :=
    ENNReal.one_le_rpow (ENNReal.one_le_ofReal.2 hM) (by linarith)
  set Mq : ℝ≥0∞ := ENNReal.ofReal M ^ (2 * d : ℝ) with hMqdef
  have hmeas_m : ∀ x, Measurable fun ω => ENNReal.ofReal (m ω x) ^ (2 * d : ℝ) := fun x =>
    (hmm x).ennreal_ofReal.pow_const _
  have hX' : Measurable fun ω => 1 + avg (latticeCube z r)
      (fun x => ENNReal.ofReal (m ω x) ^ (2 * d : ℝ)) :=
    measurable_const.add (measurable_tile_avg_ofReal_rpow m hmm z r)
  have hX : Measurable fun ω => 2 * (1 + avg (latticeCube z r)
      (fun x => ENNReal.ofReal (m ω x) ^ (2 * d : ℝ))) := measurable_const.mul hX'
  have hY := measurable_corrector_one_add_avg_nu c hcm z r
  have hXY := hX.fun_add hY
  have hI1 : ∫⁻ ω, 2 * (1 + avg (latticeCube z r)
      (fun x => ENNReal.ofReal (m ω x) ^ (2 * d : ℝ))) ∂μ ≤ 2 * (1 + Mq) := by
    rw [lintegral_const_mul _ hX']
    exact mul_le_mul_right (lintegral_one_add_avg_le μ _ hQ _ hmeas_m fun x _ => hmM x) _
  have hI2 : ∫⁻ ω, (1 + avg (latticeCube z r) (fun x => ENNReal.ofReal
      ((2 * (d : ℝ)) ^ ((2 * d : ℝ) - 1)) * ∑ j : Fin d,
        (ENNReal.ofReal (c ω (x, j)) ^ (-(2 * d : ℝ)) +
          ENNReal.ofReal (c ω (x - unit j, j)) ^ (-(2 * d : ℝ))))) ∂μ ≤
      1 + ENNReal.ofReal ((2 * (d : ℝ)) ^ ((2 * d : ℝ) - 1)) * ((d : ℝ≥0∞) * (Mq + Mq)) :=
    lintegral_one_add_avg_le μ _ hQ _ (measurable_corrector_nu_term c hcm) fun x _ =>
      lintegral_nu_majorant_le μ c hcm (fun e => (hmom e).2) _ x
  have hI3 := lintegral_cube_mean_majorant_le μ c hcm (fun e => (hmom e).1) z hr
  unfold correctorTileMajorant
  rw [lintegral_add_left hXY, lintegral_add_left hX]
  refine (add_le_add (add_le_add hI1 hI2) hI3).trans ?_
  have hK0 : 0 ≤ (2 * (d : ℝ)) ^ ((2 * d : ℝ) - 1) := by positivity
  have hMq' : Mq = ENNReal.ofReal (M ^ (2 * d)) := by
    rw [hMqdef, ENNReal.ofReal_pow hM0, ← ENNReal.rpow_natCast]
    push_cast
    rfl
  have hC : ENNReal.ofReal ((5 + 2 * d * (2 * (d : ℝ)) ^ ((2 * d : ℝ) - 1) + 2 * (d : ℝ) ^ 2) *
        M ^ (2 * d)) = (5 + 2 * (d : ℝ≥0∞) * ENNReal.ofReal ((2 * (d : ℝ)) ^ ((2 * d : ℝ) - 1)) +
          2 * (d : ℝ≥0∞) ^ 2) * Mq := by
    rw [hMq', ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity)
      (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity)]
    simp
  rw [hC, ENNReal.ofReal_pow (Nat.cast_nonneg d), ENNReal.ofReal_natCast]
  have h1 : 1 + Mq ≤ 2 * Mq := by
    rw [two_mul]
    exact add_le_add hMq le_rfl
  calc 2 * (1 + Mq) + (1 + ENNReal.ofReal ((2 * (d : ℝ)) ^ ((2 * d : ℝ) - 1)) *
        ((d : ℝ≥0∞) * (Mq + Mq))) + (d : ℝ≥0∞) ^ 2 * (1 + ENNReal.ofReal M ^ (2 * (d : ℝ)))
      ≤ 2 * (2 * Mq) + (Mq + ENNReal.ofReal ((2 * (d : ℝ)) ^ ((2 * d : ℝ) - 1)) *
        ((d : ℝ≥0∞) * (Mq + Mq))) + (d : ℝ≥0∞) ^ 2 * (2 * Mq) := by
        gcongr
    _ = _ := by ring

/-- The sizes of the tiles add up to `⌊L/r⌋^d (r+1)^d`. -/
theorem sum_card_tile_eq (L r : ℕ) :
    ∑ y ∈ tileIndex d L r, ((latticeCube (tileCorner r y) r).card : ℝ≥0∞) =
      ENNReal.ofReal (((L / r : ℕ) : ℝ) ^ d * ((r : ℝ) + 1) ^ d) := by
  have h : ∀ y : Fin d → ℕ, ((latticeCube (tileCorner r y) r).card : ℝ≥0∞) =
      ((r + 1 : ℕ) : ℝ≥0∞) ^ d := fun y => by
    rw [latticeCube, card_qbox]
    push_cast
    rfl
  simp only [h]
  rw [Finset.sum_const, card_tileIndex, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_pow (by positivity)]
  have h2 : ENNReal.ofReal ((r : ℝ) + 1) = ((r + 1 : ℕ) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_natCast]
    push_cast
    rfl
  rw [h2]
  simp

/-- `⌊L/r⌋^d (r+1)^d ≤ (2L)^d` for `1 ≤ r`. -/
theorem card_tile_sum_le {L r : ℕ} (hr : 1 ≤ r) :
    ((L / r : ℕ) : ℝ) ^ d * ((r : ℝ) + 1) ^ d ≤ 2 ^ d * (L : ℝ) ^ d := by
  have hq : ((L / r : ℕ) : ℝ) * r ≤ L := by exact_mod_cast Nat.div_mul_le_self L r
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  rw [← mul_pow, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ d
  have : ((L / r : ℕ) : ℝ) * ((r : ℝ) + 1) ≤ ((L / r : ℕ) : ℝ) * (2 * r) :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  nlinarith

/-- **The expected corrector part of the source pairing** (`e:local-corrector`): there is `C(d)`
such that, for a law with `E c^{±2d} ≤ M^{2d}` and `E m^{2d} ≤ M^{2d}` (`M ≥ 1`), `m ≥ 0`, tiles of
side `1 ≤ r ≤ L`, a deterministic `ū` with `|∇ū| ≤ K₁/L` on the cube, Dirichlet optimizers
`u_D(ω, y)` of slope `ξ_y`, and `|F| ≤ B`,
`E |L^{−d} Σ_{x ∈ box} m F (φ − ū)| ≤ C M^{2d} B K₁ r/L`: the pointwise bound
`exists_abs_corrector_source_le`, `ℰ_□(ξ·x) ≤ |ξ|² ê` with `ê = r^{−d} Σ_{e ⊂ □} w c`,
`(a b ν ê)^{1/2} ≤ (a² + b² + ν² + ê²)/4`, each square at most `1 +` an average of `2d`-th powers,
and `Σ_y |□_y| ≤ 2^d L^d`. -/
theorem exists_lintegral_abs_corrector_source_le (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (c : Ω → Edge d → ℝ) (hc : ∀ ω e, 0 < c ω e), (∀ e, Measurable fun ω => c ω e) →
      ∀ (m : Ω → Site d → ℝ), (∀ ω x, 0 ≤ m ω x) → (∀ x, Measurable fun ω => m ω x) →
      ∀ M : ℝ, 1 ≤ M → MomentBound μ c M (2 * d) →
      (∀ x, ∫⁻ ω, ENNReal.ofReal (m ω x) ^ (2 * d : ℝ) ∂μ ≤ ENNReal.ofReal M ^ (2 * d : ℝ)) →
      ∀ (D : ℝ) (L r : ℕ), 1 ≤ r → r ≤ L → ∀ (ū : Site d → ℝ) (K₁ : ℝ),
      (∀ e ∈ edgesOf (0 : Site d) L, |ū e.tgt - ū e.src| ≤ K₁ / L) →
      ∀ (uN uD : Ω → (Fin d → ℕ) → Site d → ℝ),
      (∀ ω y, IsOptimizerPair (c ω) (tileCorner r y) r (fun e _ => hc ω e) (tileSlope ū r y)
        (D • tileSlope ū r y) (uN ω y) (uD ω y)) →
      ∀ (F : Site d → ℝ) (B : ℝ), 0 ≤ B → (∀ x, |F x| ≤ B) →
      ∫⁻ ω, ENNReal.ofReal |((L : ℝ) ^ d)⁻¹ * ∑ x ∈ openBox d L,
          m ω x * F x * (trialFunction L r ū (uD ω) x - ū x)| ∂μ ≤
        ENNReal.ofReal (C * M ^ (2 * d) * B * K₁ * r / L) := by
  obtain ⟨C₀, hC₀, hC₀'⟩ := exists_abs_corrector_source_le hd
  refine ⟨Real.sqrt C₀ * 2 ^ d *
    (5 + 2 * d * (2 * (d : ℝ)) ^ ((2 * d : ℝ) - 1) + 2 * (d : ℝ) ^ 2), by positivity, ?_⟩
  intro Ω _ μ _ c hc hcm m hm0 hmm M hM hmom hmM D L r hr hrL ū K₁ hgrad uN uD hpair F B hB hF
  have hd1 : 1 ≤ d := by omega
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hy0 : (0 : Fin d → ℕ) ∈ tileIndex d L r :=
    Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (Nat.div_pos hrL hr)
  have hK : 0 ≤ K₁ / L :=
    (abs_nonneg _).trans (hgrad _ (tileCorner_edge_mem_edgesOf hy0 ⟨0, by omega⟩))
  have hK₁ : 0 ≤ K₁ := by
    by_contra h
    exact absurd hK (not_le.2 (div_neg_of_neg_of_pos (not_le.1 h) hLpos))
  have hξ : ∀ y ∈ tileIndex d L r, ∀ j : Fin d, |tileSlope ū r y j| ≤ K₁ / L :=
    fun y hy j => hgrad _ (tileCorner_edge_mem_edgesOf hy j)
  have hLinv : 0 ≤ ((L : ℝ) ^ d)⁻¹ := by positivity
  have hκ₀ : 0 ≤ Real.sqrt C₀ * r * (K₁ / L) := by positivity
  have hmeasT : ∀ y : Fin d → ℕ, Measurable fun ω =>
      ((latticeCube (tileCorner r y) r).card : ℝ≥0∞) *
        correctorTileMajorant (c ω) (m ω) (tileCorner r y) r := fun y =>
    (measurable_correctorTileMajorant c hcm m hmm _ r).const_mul _
  have hpt : ∀ ω, ENNReal.ofReal |((L : ℝ) ^ d)⁻¹ * ∑ x ∈ openBox d L,
          m ω x * F x * (trialFunction L r ū (uD ω) x - ū x)| ≤
      ENNReal.ofReal (((L : ℝ) ^ d)⁻¹ * B * (Real.sqrt C₀ * r * (K₁ / L))) *
        ∑ y ∈ tileIndex d L r, ((latticeCube (tileCorner r y) r).card : ℝ≥0∞) *
          correctorTileMajorant (c ω) (m ω) (tileCorner r y) r := by
    intro ω
    refine (hC₀' (c ω) (hc ω) (m ω) (hm0 ω) D L r hr ū (uN ω) (uD ω) (hpair ω) F B hB
      hF).trans ?_
    calc _ ≤ ENNReal.ofReal (((L : ℝ) ^ d)⁻¹ * B) * ∑ y ∈ tileIndex d L r,
          ENNReal.ofReal (Real.sqrt C₀ * r * (K₁ / L)) *
            (((latticeCube (tileCorner r y) r).card : ℝ≥0∞) *
              correctorTileMajorant (c ω) (m ω) (tileCorner r y) r) := by
          refine mul_le_mul_right (Finset.sum_le_sum fun y hy => ?_) _
          have := corrector_tile_factor_le hd1 hC₀ (hc ω) (m ω) (tileCorner r y) hr
            (tileSlope ū r y) hK (hξ y hy)
          exact ((mul_assoc _ _ _).trans_le (mul_le_mul_right this _)).trans_eq
            (mul_left_comm _ _ _)
      _ = _ := by
          rw [← Finset.mul_sum, ENNReal.ofReal_mul (mul_nonneg hLinv hB)]
          ring
  have hI : ∀ y ∈ tileIndex d L r, ∫⁻ ω, correctorTileMajorant (c ω) (m ω) (tileCorner r y) r ∂μ ≤
      ENNReal.ofReal ((5 + 2 * d * (2 * (d : ℝ)) ^ ((2 * d : ℝ) - 1) + 2 * (d : ℝ) ^ 2) *
        M ^ (2 * d)) := fun y _ =>
    lintegral_correctorTileMajorant_le μ hd1 c hcm m hmm hM hmom hmM _ hr
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal (((L : ℝ) ^ d)⁻¹ * B * (Real.sqrt C₀ * r * (K₁ / L))) *
        ∑ y ∈ tileIndex d L r, ((latticeCube (tileCorner r y) r).card : ℝ≥0∞) *
          correctorTileMajorant (c ω) (m ω) (tileCorner r y) r ∂μ := lintegral_mono hpt
    _ = ENNReal.ofReal (((L : ℝ) ^ d)⁻¹ * B * (Real.sqrt C₀ * r * (K₁ / L))) *
        ∑ y ∈ tileIndex d L r, ((latticeCube (tileCorner r y) r).card : ℝ≥0∞) *
          ∫⁻ ω, correctorTileMajorant (c ω) (m ω) (tileCorner r y) r ∂μ := by
        rw [lintegral_const_mul _ (Finset.measurable_sum _ fun y _ => hmeasT y),
          lintegral_finsetSum _ fun y _ => hmeasT y]
        congr 1
        exact Finset.sum_congr rfl fun y _ =>
          lintegral_const_mul _ (measurable_correctorTileMajorant c hcm m hmm _ r)
    _ ≤ ENNReal.ofReal (((L : ℝ) ^ d)⁻¹ * B * (Real.sqrt C₀ * r * (K₁ / L))) *
        ∑ y ∈ tileIndex d L r, ((latticeCube (tileCorner r y) r).card : ℝ≥0∞) *
          ENNReal.ofReal ((5 + 2 * d * (2 * (d : ℝ)) ^ ((2 * d : ℝ) - 1) + 2 * (d : ℝ) ^ 2) *
            M ^ (2 * d)) := by
        gcongr with y hy
        exact hI y hy
    _ = ENNReal.ofReal (((L : ℝ) ^ d)⁻¹ * B * (Real.sqrt C₀ * r * (K₁ / L)) *
        (((L / r : ℕ) : ℝ) ^ d * ((r : ℝ) + 1) ^ d) *
          ((5 + 2 * d * (2 * (d : ℝ)) ^ ((2 * d : ℝ) - 1) + 2 * (d : ℝ) ^ 2) *
            M ^ (2 * d))) := by
        rw [← Finset.sum_mul, sum_card_tile_eq, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hN : ((L : ℝ) ^ d)⁻¹ * (((L / r : ℕ) : ℝ) ^ d * ((r : ℝ) + 1) ^ d) ≤ 2 ^ d := by
          rw [inv_mul_le_iff₀ (by positivity)]
          exact (card_tile_sum_le hr).trans_eq (mul_comm _ _)
        have hP : 0 ≤ B * (Real.sqrt C₀ * r * (K₁ / L)) *
            (5 + 2 * d * (2 * (d : ℝ)) ^ ((2 * d : ℝ) - 1) + 2 * (d : ℝ) ^ 2) * M ^ (2 * d) := by
          have : 0 ≤ M := by linarith
          positivity
        calc _ = (B * (Real.sqrt C₀ * r * (K₁ / L)) *
              (5 + 2 * d * (2 * (d : ℝ)) ^ ((2 * d : ℝ) - 1) + 2 * (d : ℝ) ^ 2) * M ^ (2 * d)) *
              (((L : ℝ) ^ d)⁻¹ * (((L / r : ℕ) : ℝ) ^ d * ((r : ℝ) + 1) ^ d)) := by ring
          _ ≤ (B * (Real.sqrt C₀ * r * (K₁ / L)) *
              (5 + 2 * d * (2 * (d : ℝ)) ^ ((2 * d : ℝ) - 1) + 2 * (d : ℝ) ^ 2) * M ^ (2 * d)) *
              2 ^ d := mul_le_mul_of_nonneg_left hN hP
          _ = _ := by ring

end LatticeHC

end
