import LatticeHC.Support.AppendixA.DeviationBound
import LatticeHC.Support.AppendixA.RateProviders
import LatticeHC.Support.WeakNorm.DeviationMean
import LatticeHC.Support.WeakNorm.JDefect
import LatticeHC.Support.WeakNorm.MajorantMeasurable
import LatticeHC.Support.WeakNorm.Maximal
import LatticeHC.Support.WeakNorm.MeansGlue
import LatticeHC.Support.WeakNorm.ScaleSum
import LatticeHC.Support.WeakNorm.TailMean

/-!
# The expected flux majorant is bounded

For a law of range `R` with constant `M`, a unit `p` and `q = b_n^{-1}p`, `E J' ≤ C(d, M)`: every
scale contributes at most `C 3^{−(n−k)/2} 3^{d(n−k)/(4(d+1))} ≤ C 3^{−(n−k)/4}` (bounded deviations
and means, crude maximal bound), and the tail is bounded.
-/

open LatticeProb Matrix Finset MeasureTheory

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- **The crude maximal rate is dominated by the weight**:
`3^{d m/(4(d+1))} / √3^m ≤ (3^{-1/4})^m`, since `d/(4(d+1)) ≤ 1/4` and `√3^m = 3^{m/2}`. -/
theorem rpow_div_sqrt_three_pow_le (j m : ℕ) :
    (3 : ℝ) ^ ((j : ℝ) * (m : ℝ) / (4 * ((j : ℝ) + 1))) / Real.sqrt 3 ^ m ≤
      ((3 : ℝ) ^ (-(1 / 4 : ℝ))) ^ m := by
  have h3 : (0 : ℝ) < 3 := by norm_num
  have hs : Real.sqrt 3 ^ m = (3 : ℝ) ^ ((m : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h3.le]
    congr 1
    ring
  have hr : ((3 : ℝ) ^ (-(1 / 4 : ℝ))) ^ m = (3 : ℝ) ^ (-(1 / 4 : ℝ) * (m : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h3.le]
  rw [hs, hr, ← Real.rpow_sub h3]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h1 : (j : ℝ) * m / (4 * ((j : ℝ) + 1)) ≤ m / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith

/-- **The scale terms and the tail sum to a constant**: with the crude maximal rate
`Cm 3^{d(n-k)/(4(d+1))}` and tail `Ct/√3^n`, the scale sum is at most
`(2α + 4Cm)/(1 - 3^{-1/4}) + Ct`. -/
theorem sum_flux_scale_bounds_le {α Cm Ct : ℝ} (hα : 0 ≤ α) (hCm : 0 ≤ Cm) (hCt : 0 ≤ Ct)
    (j n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (2 * α + 4 * (Cm * (3 : ℝ) ^
        ((j : ℝ) * ((n - k : ℕ) : ℝ) / (4 * ((j : ℝ) + 1))))) / Real.sqrt 3 ^ (n - k) +
      Ct / Real.sqrt 3 ^ n ≤ (2 * α + 4 * Cm) / (1 - (3 : ℝ) ^ (-(1 / 4 : ℝ))) + Ct := by
  have hr0 : (0 : ℝ) < (3 : ℝ) ^ (-(1 / 4 : ℝ)) := by positivity
  have hr1 : (3 : ℝ) ^ (-(1 / 4 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hs1 : (1 : ℝ) ≤ Real.sqrt 3 ^ n :=
    one_le_pow₀ (by rw [Real.one_le_sqrt]; norm_num)
  have hterm : ∀ k ∈ Finset.range (n + 1), (2 * α + 4 * (Cm * (3 : ℝ) ^
        ((j : ℝ) * ((n - k : ℕ) : ℝ) / (4 * ((j : ℝ) + 1))))) / Real.sqrt 3 ^ (n - k) ≤
      (2 * α + 4 * Cm) * ((3 : ℝ) ^ (-(1 / 4 : ℝ))) ^ (n - k) := by
    intro k _
    have hx : (1 : ℝ) ≤ (3 : ℝ) ^ ((j : ℝ) * ((n - k : ℕ) : ℝ) / (4 * ((j : ℝ) + 1))) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    have hs : (0 : ℝ) < Real.sqrt 3 ^ (n - k) := by positivity
    have h1 := rpow_div_sqrt_three_pow_le j (n - k)
    calc (2 * α + 4 * (Cm * (3 : ℝ) ^
          ((j : ℝ) * ((n - k : ℕ) : ℝ) / (4 * ((j : ℝ) + 1))))) / Real.sqrt 3 ^ (n - k)
        ≤ ((2 * α + 4 * Cm) * (3 : ℝ) ^
          ((j : ℝ) * ((n - k : ℕ) : ℝ) / (4 * ((j : ℝ) + 1)))) / Real.sqrt 3 ^ (n - k) := by
          refine div_le_div_of_nonneg_right ?_ hs.le
          nlinarith
      _ = (2 * α + 4 * Cm) * ((3 : ℝ) ^
          ((j : ℝ) * ((n - k : ℕ) : ℝ) / (4 * ((j : ℝ) + 1))) / Real.sqrt 3 ^ (n - k)) := by
          rw [mul_div_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum] at hsum
  have hgeo := sum_Ico_pow_sub_le hr0.le hr1 (a := 0) (b := n + 1) (n := n) le_rfl
  rw [← Finset.range_eq_Ico, Nat.sub_self, pow_zero] at hgeo
  have h2 : (2 * α + 4 * Cm) * ∑ k ∈ Finset.range (n + 1),
      ((3 : ℝ) ^ (-(1 / 4 : ℝ))) ^ (n - k) ≤ (2 * α + 4 * Cm) / (1 - (3 : ℝ) ^ (-(1 / 4 : ℝ))) := by
    exact le_of_le_of_eq (mul_le_mul_of_nonneg_left hgeo (by positivity)) (mul_one_div _ _)
  have h3 : Ct / Real.sqrt 3 ^ n ≤ Ct := div_le_self hCt hs1
  linarith

/-- **Integrating a scale term of the flux majorant**: if `E X ≤ α` and `E (Y Z) ≤ β` then
`E (2 X + 4 Y Z)/s ≤ (2 α + 4 β)/s` for `s > 0` and `X` measurable. -/
theorem lintegral_ofReal_two_mul_add_four_mul_mul_div_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X Y Z : Ω → ℝ} (hX : Measurable X) {s α β : ℝ} (hs : 0 < s)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hXα : ∫⁻ ω, ENNReal.ofReal (X ω) ∂μ ≤ ENNReal.ofReal α)
    (hYZ : ∫⁻ ω, ENNReal.ofReal (Y ω * Z ω) ∂μ ≤ ENNReal.ofReal β) :
    ∫⁻ ω, ENNReal.ofReal ((2 * X ω + 4 * Y ω * Z ω) / s) ∂μ ≤
      ENNReal.ofReal ((2 * α + 4 * β) / s) := by
  have hpt : ∀ ω, ENNReal.ofReal ((2 * X ω + 4 * Y ω * Z ω) / s) ≤
      ENNReal.ofReal (2 / s) * ENNReal.ofReal (X ω) +
        ENNReal.ofReal (4 / s) * ENNReal.ofReal (Y ω * Z ω) := by
    intro ω
    have h : (2 * X ω + 4 * Y ω * Z ω) / s = 2 / s * X ω + 4 / s * (Y ω * Z ω) := by ring
    rw [h]
    refine ENNReal.ofReal_add_le.trans ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
  have hmeas : Measurable fun ω => ENNReal.ofReal (2 / s) * ENNReal.ofReal (X ω) :=
    (ENNReal.measurable_ofReal.comp hX).const_mul _
  calc ∫⁻ ω, ENNReal.ofReal ((2 * X ω + 4 * Y ω * Z ω) / s) ∂μ
      ≤ ∫⁻ ω, (ENNReal.ofReal (2 / s) * ENNReal.ofReal (X ω) +
        ENNReal.ofReal (4 / s) * ENNReal.ofReal (Y ω * Z ω)) ∂μ := lintegral_mono hpt
    _ = ENNReal.ofReal (2 / s) * ∫⁻ ω, ENNReal.ofReal (X ω) ∂μ +
        ENNReal.ofReal (4 / s) * ∫⁻ ω, ENNReal.ofReal (Y ω * Z ω) ∂μ := by
        rw [lintegral_add_left hmeas, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (2 / s) * ENNReal.ofReal α + ENNReal.ofReal (4 / s) * ENNReal.ofReal β :=
        add_le_add (by gcongr) (by gcongr)
    _ = ENNReal.ofReal ((2 * α + 4 * β) / s) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

/-- **The integral of the positive part of a sum is at most the sum of the integrals**: for
measurable `F i` and `G`. -/
theorem lintegral_ofReal_sum_add_le {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {F : ι → Ω → ℝ} {G : Ω → ℝ} (hF : ∀ i ∈ s, Measurable (F i))
    (hG : Measurable G) :
    ∫⁻ ω, ENNReal.ofReal (∑ i ∈ s, F i ω + G ω) ∂μ ≤
      ∑ i ∈ s, ∫⁻ ω, ENNReal.ofReal (F i ω) ∂μ + ∫⁻ ω, ENNReal.ofReal (G ω) ∂μ := by
  classical
  have hsum : ∀ (t : Finset ι) (ω : Ω),
      ENNReal.ofReal (∑ i ∈ t, F i ω) ≤ ∑ i ∈ t, ENNReal.ofReal (F i ω) := by
    intro t ω
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact ENNReal.ofReal_add_le.trans (add_le_add le_rfl ih)
  calc ∫⁻ ω, ENNReal.ofReal (∑ i ∈ s, F i ω + G ω) ∂μ
      ≤ ∫⁻ ω, (∑ i ∈ s, ENNReal.ofReal (F i ω) + ENNReal.ofReal (G ω)) ∂μ :=
        lintegral_mono fun ω => ENNReal.ofReal_add_le.trans (add_le_add (hsum s ω) le_rfl)
    _ = ∑ i ∈ s, ∫⁻ ω, ENNReal.ofReal (F i ω) ∂μ + ∫⁻ ω, ENNReal.ofReal (G ω) ∂μ := by
        have hGm : Measurable fun ω => ENNReal.ofReal (G ω) := ENNReal.measurable_ofReal.comp hG
        have hFm : ∀ i ∈ s, Measurable fun ω => ENNReal.ofReal (F i ω) := fun i hi =>
          ENNReal.measurable_ofReal.comp (hF i hi)
        rw [lintegral_add_right _ hGm, lintegral_finsetSum _ hFm]

section FluxMajorantMean

variable {d : ℕ}

/-- The average over the subcubes of scale `k` of `|q − A_Q p|²` is measurable in the
environment. -/
theorem measurable_avg_flux_deviation {Ω : Type*} [MeasurableSpace Ω] {c : Ω → Edge d → ℝ}
    (hc : ∀ ω e, 0 < c ω e) (hcm : ∀ e, Measurable fun ω => c ω e) (n k : ℕ)
    (p q : Fin d → ℝ) :
    Measurable fun ω => ((triadicIndex d (n - k)).card : ℝ)⁻¹ * ∑ y ∈ triadicIndex d (n - k),
      (q - coarseA (c ω) (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc ω e) *ᵥ p) ⬝ᵥ
        (q - coarseA (c ω) (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc ω e) *ᵥ p) := by
  refine measurable_const.mul (Finset.measurable_sum _ fun y _ => ?_)
  have hv : ∀ i, Measurable fun ω =>
      (q - coarseA (c ω) (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc ω e) *ᵥ p) i := by
    intro i
    simp only [Pi.sub_apply]
    have hm := measurable_mulVec_apply (v := fun _ => p)
      (measurable_coarseA_cube hcm hc (triadicCorner 0 k y) (3 ^ k))
      (fun j => measurable_const) i
    exact measurable_const.sub hm
  exact measurable_dotProduct_apply hv hv

/-- **The flux majorant is integrated scale by scale**: if the expectations of the deviation
average, of the maximal term and of the tail are at most `α`, `β_k` and `T`, then
`E J' ≤ Σ_{k ≤ n} (2 α + 4 β_k)/√3^{n−k} + T`. -/
theorem lintegral_fluxMajorant_le_of_scale_bounds {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {c : Ω → Edge d → ℝ} (hc : ∀ ω e, 0 < c ω e)
    (hcm : ∀ e, Measurable fun ω => c ω e) (n : ℕ) (p q : Fin d → ℝ) {α T : ℝ} {β : ℕ → ℝ}
    (hα : 0 ≤ α) (hβ : ∀ k, 0 ≤ β k) (hT : 0 ≤ T)
    (hX : ∀ k ∈ Finset.range (n + 1), ∫⁻ ω, ENNReal.ofReal
      (((triadicIndex d (n - k)).card : ℝ)⁻¹ * ∑ y ∈ triadicIndex d (n - k),
        (q - coarseA (c ω) (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc ω e) *ᵥ p) ⬝ᵥ
          (q - coarseA (c ω) (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc ω e) *ᵥ p)) ∂μ ≤
        ENNReal.ofReal α)
    (hY : ∀ k ∈ Finset.range (n + 1), ∫⁻ ω, ENNReal.ofReal
      (maxTraceA (c ω) (hc ω) n k * jDefect (c ω) (hc ω) n k p q) ∂μ ≤ ENNReal.ofReal (β k))
    (hZ : ∫⁻ ω, ENNReal.ofReal
      (((edgesOf (0 : Site d) (3 ^ n)).sup fun e => (c ω e).toNNReal : NNReal) *
        (2 * jValue (c ω) 0 (3 ^ n) (fun e _ => hc ω e) p q) / (3 : ℝ) ^ n) ∂μ ≤
        ENNReal.ofReal T) :
    ∫⁻ ω, ENNReal.ofReal (fluxMajorant (c ω) (hc ω) n p q) ∂μ ≤
      ENNReal.ofReal
        (∑ k ∈ Finset.range (n + 1), (2 * α + 4 * β k) / Real.sqrt 3 ^ (n - k) + T) := by
  unfold fluxMajorant
  refine le_trans (lintegral_ofReal_sum_add_le (Finset.range (n + 1)) ?_ ?_) ?_
  · intro k _
    refine Measurable.div_const (Measurable.add ?_ ?_) _
    · exact measurable_const.mul (measurable_avg_flux_deviation hc hcm n k p q)
    · exact (measurable_const.mul (measurable_maxTraceA hcm hc n k)).mul
        (measurable_jDefect hcm hc n k p q)
  · refine Measurable.div_const (Measurable.mul ?_ ?_) _
    · refine Measurable.coe_nnreal_real (measurable_finset_sup_nnreal _ fun e _ => ?_)
      exact Measurable.real_toNNReal (hcm e)
    · exact measurable_const.mul (measurable_jValue_cube hcm hc _ _ p q)
  · have hb : ∀ k, 0 ≤ (2 * α + 4 * β k) / Real.sqrt 3 ^ (n - k) := fun k => by
      have := hβ k
      positivity
    rw [ENNReal.ofReal_add (Finset.sum_nonneg fun k _ => hb k) hT,
      ENNReal.ofReal_sum_of_nonneg fun k _ => hb k]
    refine add_le_add (Finset.sum_le_sum fun k hk => ?_) hZ
    exact lintegral_ofReal_two_mul_add_four_mul_mul_div_le
      (measurable_avg_flux_deviation hc hcm n k p q) (by positivity) hα (hβ k) (hX k hk)
      (hY k hk)

end FluxMajorantMean

/-- **The expected flux majorant is bounded**: for a law of range `R` with constant `M`, a unit `p`
and `q = b_n^{-1} p`, `E J' ≤ C(d, M)`: each scale contributes at most `C 3^{−(n−k)/2}
3^{d(n−k)/(4(d+1))}` (deviations and `(a_k − b_n^{-1})²` bounded, crude maximal bound), which is
summable, and the tail is bounded. -/
theorem exists_lintegral_fluxMajorant_le {d : ℕ} (hd : 2 ≤ d) (M : ℝ) (hM : 2 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 ≤ R →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (c : Ω → Edge d → ℝ) (hc : ∀ ω e, 0 < c ω e), (∀ e, Measurable fun ω => c ω e) →
        IsFiniteRangeLaw d M R μ c → ∀ a b : ℕ → ℝ,
        (∀ n i j, ∫ ω, triadicA c hc n ω i j ∂μ = a n * (1 : Matrix (Fin d) (Fin d) ℝ) i j ∧
          ∫ ω, triadicB c hc n ω i j ∂μ = b n * (1 : Matrix (Fin d) (Fin d) ℝ) i j) →
        ∀ (n : ℕ) (p : Fin d → ℝ), p ⬝ᵥ p = 1 →
        ∫⁻ ω, ENNReal.ofReal (fluxMajorant (c ω) (hc ω) n p ((b n)⁻¹ • p)) ∂μ ≤
          ENNReal.ofReal C := by
  have hM1 : (1 : ℝ) ≤ M := by linarith
  have hM0 : (0 : ℝ) < M := by linarith
  obtain ⟨Cm, hCm0, hCm⟩ := exists_lintegral_maxTrace_mul_jDefect_le (d := d) M (M ^ 2) hM1
    (by positivity)
  obtain ⟨Ct, hCt0, hCt⟩ := exists_lintegral_tail_le (d := d) M (M ^ 2) hM1 (by positivity)
  have hr1 : 0 < 1 - (3 : ℝ) ^ (-(1 / 4 : ℝ)) :=
    sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = 2 * (2 * (2 * ((d : ℝ) * M) ^ 2 + 2 * M ^ 2)) + 2 * M ^ 2 :=
    ⟨_, rfl⟩
  have hα0 : 0 ≤ α := by
    rw [hα]
    positivity
  refine ⟨(2 * α + 4 * Cm) / (1 - (3 : ℝ) ^ (-(1 / 4 : ℝ))) + Ct, by positivity, ?_⟩
  intro R _hR Ω _ μ _ c hc hcm hlaw a b hab n p hp
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hP : momentExp d = 64 * ((d : ℝ) + 1) := rfl
  have hmom2 : MomentBound μ c M 2 :=
    momentBound_of_isFiniteRangeLaw hcm hlaw (by norm_num) (by rw [hP]; linarith)
  have hmom4 : MomentBound μ c M (4 * ((d : ℝ) + 1)) :=
    momentBound_of_isFiniteRangeLaw hcm hlaw (by positivity) (by rw [hP]; linarith)
  have hmom2d : MomentBound μ c M (2 * ((d : ℝ) + 1)) :=
    momentBound_of_isFiniteRangeLaw hcm hlaw (by positivity) (by rw [hP]; linarith)
  obtain ⟨hmeans, -, -⟩ :=
      scalar_means_bounds_and_antitone_of_eq_mul_one (by omega : 1 ≤ d) hM0 μ c hc hcm hlaw a b hab
  have hMi : 0 < M⁻¹ := inv_pos.2 hM0
  have ha : ∀ k, |a k| ≤ M := fun k => by
    obtain ⟨h1, h2, -⟩ := hmeans k
    exact abs_le.2 ⟨by linarith, h2⟩
  have hb : ∀ k, |b k| ≤ M := fun k => by
    obtain ⟨-, -, h3, h4, -⟩ := hmeans k
    exact abs_le.2 ⟨by linarith, h4⟩
  have hbinv : ∀ k, (b k)⁻¹ ≤ M ∧ 0 < (b k)⁻¹ := fun k => by
    obtain ⟨-, -, h3, -⟩ := hmeans k
    refine ⟨?_, inv_pos.2 (lt_of_lt_of_le hMi h3)⟩
    calc (b k)⁻¹ ≤ M⁻¹⁻¹ := inv_anti₀ hMi h3
      _ = M := inv_inv M
  have hq : ((b n)⁻¹ • p) ⬝ᵥ ((b n)⁻¹ • p) ≤ M ^ 2 := by
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, hp, mul_one]
    obtain ⟨h1, h2⟩ := hbinv n
    nlinarith
  refine (lintegral_fluxMajorant_le_of_scale_bounds hc hcm n p ((b n)⁻¹ • p) hα0
    (β := fun k => Cm * (3 : ℝ) ^ ((d : ℝ) * ((n - k : ℕ) : ℝ) / (4 * ((d : ℝ) + 1))))
    (T := Ct / Real.sqrt 3 ^ n) (fun k => by positivity) (by positivity) ?_ ?_ ?_).trans ?_
  · intro k _
    refine ((lintegral_avg_deviation_le hc hcm hlaw.1 a b (n := n) (k := k) p hp).2).trans ?_
    have hv := coarseDeviation_le hc hcm hmom2 ha hb k
    have hsq : (a k - (b n)⁻¹) ^ 2 ≤ M ^ 2 := by
      obtain ⟨h1, h2, h3, -⟩ := hmeans k
      obtain ⟨h4, h5⟩ := hbinv n
      exact sq_le_sq' (by linarith) (by linarith)
    calc 2 * coarseDeviation μ c hc a b k + ENNReal.ofReal (2 * (a k - (b n)⁻¹) ^ 2)
        ≤ 2 * ENNReal.ofReal (2 * (2 * ((d : ℝ) * M) ^ 2 + 2 * M ^ 2)) +
          ENNReal.ofReal (2 * M ^ 2) :=
          add_le_add (by gcongr) (ENNReal.ofReal_le_ofReal (by linarith))
      _ = ENNReal.ofReal α := by
          have h2 := ENNReal.ofReal_mul (p := (2 : ℝ))
            (q := 2 * (2 * ((d : ℝ) * M) ^ 2 + 2 * M ^ 2)) (by norm_num)
          rw [ENNReal.ofReal_ofNat] at h2
          rw [hα, ENNReal.ofReal_add (by positivity) (by positivity), h2]
  · intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    exact (hCm μ c hc hcm hmom2 hmom4 n k p ((b n)⁻¹ • p) hkn hp.le hq).2
  · exact (hCt μ c hc hcm hmom2 hmom2d n p ((b n)⁻¹ • p) hp.le hq).2
  · exact ENNReal.ofReal_le_ofReal (sum_flux_scale_bounds_le hα0 hCm0 hCt0 d n)

end LatticeHC

end
