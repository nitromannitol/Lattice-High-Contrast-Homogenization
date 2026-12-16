import LatticeHC.Support.AppendixA.RateProviders
import LatticeHC.Support.WeakNorm.DeviationMean
import LatticeHC.Support.WeakNorm.DivCurlIntegrated
import LatticeHC.Support.WeakNorm.FluxMajorantMean
import LatticeHC.Support.WeakNorm.GradMajorantMean
import LatticeHC.Support.WeakNorm.JDefect
import LatticeHC.Support.WeakNorm.Maximal
import LatticeHC.Support.WeakNorm.MeansGlue
import LatticeHC.Support.WeakNorm.TailMean

/-!
# The first clause of the weak-norm input

The estimate (e:weak-input-hc) in the form of the first clause of
`LatticeHC.Frozen.weak_norm_input`: for `κ₀ ≤ 1/2`, `C₀ ≥ 1` and `M ≥ 2` there is `C` with
`δ_n² ≤ C(Σ_{k=r_R}^n 3^{−κ₀(n−k)}(v_k + δ_k − δ_n) + 3^{−κ₀(n−r_R)})` for every law of
range `R` with constant `M` and `n ≥ r_R + 4`. It combines the integrated div–curl inequality with
the expected gradient and flux majorants; for `n < r_R + m₀ + 2` the bound `δ_n ≤ M` suffices.
-/

open LatticeProb Matrix Finset MeasureTheory

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- Squaring a lower bound `c₀ δ − KΔ ≤ W` with `Δ² ≤ E D`, `g D ≤ t` and `W² = Q t`. -/
theorem sq_le_of_sub_le_sqrt_bound {c₀ K W δ Δ D E g t Q : ℝ} (hc₀ : 0 < c₀)
    (hE : 0 ≤ E) (hg : 0 < g) (hδ : 0 ≤ δ)
    (hmain : c₀ * δ - K * Δ ≤ W) (hΔD : Δ ^ 2 ≤ E * D) (hgD : g * D ≤ t)
    (hW2 : W ^ 2 = Q * t) :
    δ ^ 2 ≤ 2 / c₀ ^ 2 * (K ^ 2 * E * g⁻¹ + Q) * t := by
  have h1 : (c₀ * δ) ^ 2 ≤ (K * Δ + W) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have h2 : (c₀ * δ) ^ 2 ≤ 2 * (K ^ 2 * (E * D) + Q * t) := by
    nlinarith [sq_nonneg (K * Δ - W), mul_le_mul_of_nonneg_left hΔD (sq_nonneg K)]
  have hD : D ≤ g⁻¹ * t := by
    rw [← div_eq_inv_mul, le_div_iff₀ hg]
    linarith
  have h3 : E * D ≤ E * (g⁻¹ * t) := mul_le_mul_of_nonneg_left hD hE
  have h4 : c₀ ^ 2 * δ ^ 2 ≤ 2 * (K ^ 2 * E * g⁻¹ + Q) * t := by
    nlinarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg K)]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

/-- The extended-real step of `weak_input_hc` at large `n`: the div–curl inequality
`c₀ δ − KΔ ≤ C_d X^{1/2} Y^{1/2}` with `X ≤ C₁ T`, `Y ≤ C₂` and `T ≥ g D` (a single term of the
weighted sum), together with `Δ² ≤ E D`, gives `δ² ≤ C T` for any
`C ≥ 2/c₀² (K² E g⁻¹ + C_d² C₁ C₂)` (trivial when `T = ∞`). -/
theorem ofReal_sq_le_mul_of_divCurl {c₀ K Cd C₁ C₂ δ Δ D E g C : ℝ} {X Y T : ENNReal}
    (hc₀ : 0 < c₀) (hCd : 0 ≤ Cd) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hE : 0 ≤ E)
    (hg : 0 < g) (hδ : 0 ≤ δ) (hΔD : Δ ^ 2 ≤ E * D)
    (hT : ENNReal.ofReal g * ENNReal.ofReal D ≤ T)
    (hX : X ≤ ENNReal.ofReal C₁ * T) (hY : Y ≤ ENNReal.ofReal C₂)
    (hD2 : ENNReal.ofReal (c₀ * δ - K * Δ) ≤
      ENNReal.ofReal Cd * X ^ (1 / 2 : ℝ) * Y ^ (1 / 2 : ℝ))
    (hC : 2 / c₀ ^ 2 * (K ^ 2 * E * g⁻¹ + Cd ^ 2 * C₁ * C₂) ≤ C) (hC0 : 0 < C) :
    ENNReal.ofReal (δ ^ 2) ≤ ENNReal.ofReal C * T := by
  by_cases hTtop : T = ⊤
  · rw [hTtop, ENNReal.mul_top (by simpa using hC0)]
    exact le_top
  · obtain ⟨t, ht, rfl⟩ : ∃ t : ℝ, 0 ≤ t ∧ T = ENNReal.ofReal t :=
      ⟨T.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hTtop).symm⟩
    rw [← ENNReal.ofReal_mul hg.le, ENNReal.ofReal_le_ofReal_iff ht] at hT
    rw [← ENNReal.ofReal_mul hC₁] at hX
    have hX' : X ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (C₁ * t) ^ (1 / 2 : ℝ) :=
      ENNReal.rpow_le_rpow hX (by norm_num)
    have hY' : Y ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal C₂ ^ (1 / 2 : ℝ) :=
      ENNReal.rpow_le_rpow hY (by norm_num)
    have h3 : ENNReal.ofReal (c₀ * δ - K * Δ) ≤
        ENNReal.ofReal (Cd * Real.sqrt (C₁ * t) * Real.sqrt C₂) := by
      refine hD2.trans ?_
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hCd, Real.sqrt_eq_rpow,
        Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
        ← ENNReal.ofReal_rpow_of_nonneg hC₂ (by norm_num)]
      gcongr
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
    have hW2 : (Cd * Real.sqrt (C₁ * t) * Real.sqrt C₂) ^ 2 = Cd ^ 2 * C₁ * C₂ * t := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hC₂]
      ring
    have h4 := sq_le_of_sub_le_sqrt_bound hc₀ hE hg hδ h3 hΔD hT hW2
    rw [← ENNReal.ofReal_mul hC0.le, ENNReal.ofReal_le_ofReal_iff (by positivity)]
    refine h4.trans ?_
    exact mul_le_mul_of_nonneg_right hC ht

/-- The coarse gap `(a_k − a_n) + (b_k − b_n)/b_n²` of the div–curl inequality is nonnegative and
its square is at most `M⁵ (δ_k − δ_n)`, `δ = a − b⁻¹`: for `a` and `b` antitone with
`b_n ≥ M⁻¹`, `b_k ≤ M` and `0 ≤ δ_n`, `δ_k ≤ M`. -/
theorem divCurl_gap_sq_le {M ak an bk bn : ℝ} (hM : 1 ≤ M) (hbn : M⁻¹ ≤ bn) (hbk : bk ≤ M)
    (hb : bn ≤ bk) (ha : an ≤ ak) (hakM : ak - bk⁻¹ ≤ M) (hdn : 0 ≤ an - bn⁻¹) :
    0 ≤ ak - an + (bk - bn) / bn ^ 2 ∧
      (ak - an + (bk - bn) / bn ^ 2) ^ 2 ≤ M ^ 5 * (ak - bk⁻¹ - (an - bn⁻¹)) := by
  have hM0 : 0 < M := by linarith
  have hbn0 : 0 < bn := lt_of_lt_of_le (inv_pos.2 hM0) hbn
  have hbk0 : 0 < bk := lt_of_lt_of_le hbn0 hb
  have hMbn : 1 ≤ M * bn := by
    have := mul_le_mul_of_nonneg_left hbn hM0.le
    rwa [mul_inv_cancel₀ hM0.ne'] at this
  have hD : ak - bk⁻¹ - (an - bn⁻¹) = (ak - an) + (bk - bn) / (bk * bn) := by
    field_simp
    ring
  have h1 : (bk - bn) / bn ^ 2 ≤ M ^ 2 * ((bk - bn) / (bk * bn)) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have hbkbn : bk ≤ M ^ 2 * bn := by nlinarith
    have : 0 ≤ (bk - bn) * bn := mul_nonneg (by linarith) hbn0.le
    nlinarith [mul_le_mul_of_nonneg_left hbkbn this]
  have h2 : 0 ≤ (bk - bn) / (bk * bn) := div_nonneg (by linarith) (by positivity)
  have hD0 : 0 ≤ ak - bk⁻¹ - (an - bn⁻¹) := by rw [hD]; linarith
  have hDM : ak - bk⁻¹ - (an - bn⁻¹) ≤ M := by linarith
  have hΔ0 : 0 ≤ ak - an + (bk - bn) / bn ^ 2 :=
    add_nonneg (by linarith) (div_nonneg (by linarith) (by positivity))
  have hΔM : ak - an + (bk - bn) / bn ^ 2 ≤ M ^ 2 * (ak - bk⁻¹ - (an - bn⁻¹)) := by
    rw [hD]
    nlinarith [mul_nonneg (by nlinarith : (0 : ℝ) ≤ M ^ 2 - 1) (by linarith : 0 ≤ ak - an)]
  refine ⟨hΔ0, ?_⟩
  calc (ak - an + (bk - bn) / bn ^ 2) ^ 2
      ≤ (M ^ 2 * (ak - bk⁻¹ - (an - bn⁻¹))) ^ 2 := pow_le_pow_left₀ hΔ0 hΔM 2
    _ = M ^ 4 * ((ak - bk⁻¹ - (an - bn⁻¹)) * (ak - bk⁻¹ - (an - bn⁻¹))) := by ring
    _ ≤ M ^ 4 * ((ak - bk⁻¹ - (an - bn⁻¹)) * M) := by gcongr
    _ = M ^ 5 * (ak - bk⁻¹ - (an - bn⁻¹)) := by ring

/-- Faster exponential decay shrinks the weighted sum of the target of `weak_input_hc`: for
`κ ≤ κ'` and `ℓ ≤ n`, the sum with weights `3^{−κ'(n−k)}` is at most the one with weights
`3^{−κ(n−k)}`. -/
theorem weighted_sum_le_of_exponent_le {κ κ' : ℝ} (h : κ ≤ κ') {ℓ n : ℕ} (hℓn : ℓ ≤ n)
    (f : ℕ → ENNReal) :
    ∑ k ∈ Finset.Icc ℓ n, ENNReal.ofReal ((3 : ℝ) ^ (-(κ' * ((n : ℝ) - k)))) * f k +
        ENNReal.ofReal ((3 : ℝ) ^ (-(κ' * ((n : ℝ) - ℓ)))) ≤
      ∑ k ∈ Finset.Icc ℓ n, ENNReal.ofReal ((3 : ℝ) ^ (-(κ * ((n : ℝ) - k)))) * f k +
        ENNReal.ofReal ((3 : ℝ) ^ (-(κ * ((n : ℝ) - ℓ)))) := by
  have hw : ∀ k : ℕ, k ≤ n → ENNReal.ofReal ((3 : ℝ) ^ (-(κ' * ((n : ℝ) - k)))) ≤
      ENNReal.ofReal ((3 : ℝ) ^ (-(κ * ((n : ℝ) - k)))) := fun k hk =>
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by nlinarith [(Nat.cast_le (α := ℝ)).2 hk]))
  exact add_le_add (Finset.sum_le_sum fun k hk =>
    mul_le_mul_left (hw k (Finset.mem_Icc.1 hk).2) _) (hw ℓ hℓn)

/-- The trivial bound of `weak_input_hc` below the entry scale plus the depth: if
`ℓ ≤ n < ℓ + m + 2` and `κ ≤ 1/2`, then `M² ≤ M² 3^{(m+2)/2} · 3^{−κ(n−ℓ)}`. -/
theorem sq_le_mul_rpow_of_lt_add {M κ : ℝ} {m ℓ n : ℕ} (hκ : κ ≤ 1 / 2) (hℓn : ℓ ≤ n)
    (hn : n < m + 2 + ℓ) :
    M ^ 2 ≤ M ^ 2 * (3 : ℝ) ^ ((1 / 2 : ℝ) * ((m : ℝ) + 2)) *
      (3 : ℝ) ^ (-(κ * ((n : ℝ) - ℓ))) := by
  have hn' : (n : ℝ) - ℓ ≤ (m : ℝ) + 2 := by
    have : n ≤ m + 2 + ℓ := hn.le
    have h2 : (n : ℝ) ≤ (m : ℝ) + 2 + ℓ := by exact_mod_cast this
    linarith
  have hnℓ : (0 : ℝ) ≤ (n : ℝ) - ℓ := sub_nonneg.2 (Nat.cast_le.2 hℓn)
  have h1 : 1 ≤ (3 : ℝ) ^ ((1 / 2 : ℝ) * ((m : ℝ) + 2)) * (3 : ℝ) ^ (-(κ * ((n : ℝ) - ℓ))) := by
    rw [← Real.rpow_add (by norm_num)]
    apply Real.one_le_rpow (by norm_num)
    nlinarith
  calc M ^ 2 = M ^ 2 * 1 := (mul_one _).symm
    _ ≤ M ^ 2 * ((3 : ℝ) ^ ((1 / 2 : ℝ) * ((m : ℝ) + 2)) *
        (3 : ℝ) ^ (-(κ * ((n : ℝ) - ℓ)))) := mul_le_mul_of_nonneg_left h1 (sq_nonneg M)
    _ = _ := by ring

/-- **The first clause of the weak-norm input** (e:weak-input-hc): for `κ₀ ≤ 1/2` and
`C₀ ≥ 1`, for every `M ≥ 2` there is `C` such that for every law of range `R` with constant `M` and
its scalar means, for `n ≥ r_R + 4`,
`δ_n² ≤ C(Σ_{k=r_R}^n 3^{−κ₀(n−k)}(v_k + δ_k − δ_n) + 3^{−κ₀(n−r_R)})`, `r_R = ⌈log₃(C₀(R+1))⌉`.
Route: the integrated div–curl inequality with `p = e_1`, `q = b_n^{-1}p`; the expected majorants
(deviation, maximal and tail terms); the bounds and monotonicity of the means; and the trivial bound
`δ_n² ≤ C(M)` for `n < r_R + m₀ + 2`. -/
theorem weak_input_hc {d : ℕ} (hd : 2 ≤ d) (κ₀ C₀ : ℝ) (hκ₀ : κ₀ ≤ 1 / 2)
    (hC₀ : 1 ≤ C₀) :
    ∀ M : ℝ, 2 ≤ M → ∃ C : ℝ, ∀ R : ℝ, 0 ≤ R →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (c : Ω → Edge d → ℝ) (hc : ∀ ω e, 0 < c ω e), (∀ e, Measurable fun ω => c ω e) →
        IsFiniteRangeLaw d M R μ c → ∀ a b : ℕ → ℝ,
        (∀ n i j, ∫ ω, triadicA c hc n ω i j ∂μ = a n * (1 : Matrix (Fin d) (Fin d) ℝ) i j ∧
          ∫ ω, triadicB c hc n ω i j ∂μ = b n * (1 : Matrix (Fin d) (Fin d) ℝ) i j) →
        ∀ n : ℕ, ⌈Real.logb 3 (C₀ * (R + 1))⌉₊ + 4 ≤ n →
          ENNReal.ofReal ((a n - (b n)⁻¹) ^ 2) ≤ ENNReal.ofReal C *
            (∑ k ∈ Finset.Icc ⌈Real.logb 3 (C₀ * (R + 1))⌉₊ n,
                ENNReal.ofReal ((3 : ℝ) ^ (-(κ₀ * ((n : ℝ) - k)))) *
                  (coarseDeviation μ c hc a b k +
                    ENNReal.ofReal (a k - (b k)⁻¹ - (a n - (b n)⁻¹))) +
              ENNReal.ofReal
                ((3 : ℝ) ^ (-(κ₀ * ((n : ℝ) - ⌈Real.logb 3 (C₀ * (R + 1))⌉₊))))) := by
  intro M hM
  have hM1 : 1 ≤ M := by linarith
  obtain ⟨m₀, Cd, K, hCd, hK, hD2⟩ := exists_divCurl_integrated.{u_1} (d := d)
  obtain ⟨C₁, hC₁, hG⟩ := exists_lintegral_gradMajorant_le.{u_1} hd M hM
  obtain ⟨C₂, hC₂, hJ⟩ := exists_lintegral_fluxMajorant_le.{u_1} hd M hM
  have hg : 0 < (3 : ℝ) ^ (-(κ₀ * (m₀ : ℝ))) := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨2 / ((1 / 2 : ℝ) ^ d / 4) ^ 2 * (K ^ 2 * M ^ 5 * ((3 : ℝ) ^ (-(κ₀ * (m₀ : ℝ))))⁻¹ +
    Cd ^ 2 * C₁ * C₂) + M ^ 2 * (3 : ℝ) ^ ((1 / 2 : ℝ) * ((m₀ : ℝ) + 2)) + 1, ?_⟩
  intro R hR Ω _ μ _ c hc hcm hlaw a b hab n hn
  have hRℓ := lt_three_pow_ceil_logb hC₀ hR
  obtain ⟨hprops, hanti, hbanti⟩ :=
    scalar_means_bounds_and_antitone_of_eq_mul_one (by omega) (by linarith) μ c hc hcm hlaw a b hab
  set ℓ := ⌈Real.logb 3 (C₀ * (R + 1))⌉₊ with hℓ
  set T : ENNReal := ∑ k ∈ Finset.Icc ℓ n,
    ENNReal.ofReal ((3 : ℝ) ^ (-(κ₀ * ((n : ℝ) - k)))) *
      (coarseDeviation μ c hc a b k + ENNReal.ofReal (a k - (b k)⁻¹ - (a n - (b n)⁻¹))) +
    ENNReal.ofReal ((3 : ℝ) ^ (-(κ₀ * ((n : ℝ) - ℓ)))) with hT
  have hn0 := (hprops n).2.2.2.2.1
  have hnM := (hprops n).2.2.2.2.2
  by_cases hcase : m₀ + 2 + ℓ ≤ n
  · have hb0 : 0 < b n := lt_of_lt_of_le (inv_pos.2 (by linarith)) (hprops n).2.2.1
    have hmom : MomentBound μ c M 1 := by
      refine momentBound_of_isFiniteRangeLaw hcm hlaw (by norm_num) ?_
      have hP : momentExp d = 64 * ((d : ℝ) + 1) := rfl
      rw [hP]
      have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      linarith
    have hp : (Pi.single (⟨0, by omega⟩ : Fin d) (1 : ℝ)) ⬝ᵥ
        (Pi.single (⟨0, by omega⟩ : Fin d) (1 : ℝ)) = 1 := by simp
    have hgap := divCurl_gap_sq_le hM1 (hprops n).2.2.1 (hprops (n - m₀)).2.2.2.1
      (hbanti (Nat.sub_le n m₀)) (hanti (Nat.sub_le n m₀)) (hprops (n - m₀)).2.2.2.2.2 hn0
    have hD2' := hD2 μ c hc hcm hlaw.1 hmom a b hab n (by omega)
      (Pi.single (⟨0, by omega⟩ : Fin d) (1 : ℝ)) hp hb0 hn0 hgap.1
    have hX := hG R hR μ c hc hcm hlaw a b hab ℓ n hRℓ (by omega)
      (Pi.single (⟨0, by omega⟩ : Fin d) (1 : ℝ)) hp
    have hY := hJ R hR μ c hc hcm hlaw a b hab n (Pi.single (⟨0, by omega⟩ : Fin d) (1 : ℝ)) hp
    have hXT := hX.trans (mul_le_mul_right (weighted_sum_le_of_exponent_le hκ₀ (by omega)
      (fun k => coarseDeviation μ c hc a b k +
        ENNReal.ofReal (a k - (b k)⁻¹ - (a n - (b n)⁻¹)))) _)
    have hsingle : ENNReal.ofReal ((3 : ℝ) ^ (-(κ₀ * (m₀ : ℝ)))) *
        ENNReal.ofReal (a (n - m₀) - (b (n - m₀))⁻¹ - (a n - (b n)⁻¹)) ≤ T := by
      have h1 := Finset.single_le_sum (s := Finset.Icc ℓ n)
        (f := fun k : ℕ => ENNReal.ofReal ((3 : ℝ) ^
          (-(κ₀ * ((n : ℝ) - k)))) * (coarseDeviation μ c hc a b k +
          ENNReal.ofReal (a k - (b k)⁻¹ - (a n - (b n)⁻¹)))) (fun k _ => bot_le)
        (Finset.mem_Icc.2 ⟨by omega, Nat.sub_le n m₀⟩)
      have hcast : ((n : ℝ) - ((n - m₀ : ℕ) : ℝ)) = m₀ := by
        rw [Nat.cast_sub (by omega)]
        ring
      simp only [hcast] at h1
      exact (mul_le_mul_right le_add_self _).trans (h1.trans le_self_add)
    have hCB : 0 ≤ M ^ 2 * (3 : ℝ) ^ ((1 / 2 : ℝ) * ((m₀ : ℝ) + 2)) := by positivity
    have hCA : 2 / ((1 / 2 : ℝ) ^ d / 4) ^ 2 * (K ^ 2 * M ^ 5 *
        ((3 : ℝ) ^ (-(κ₀ * (m₀ : ℝ))))⁻¹ + Cd ^ 2 * C₁ * C₂) ≤ 2 / ((1 / 2 : ℝ) ^ d / 4) ^ 2 *
        (K ^ 2 * M ^ 5 * ((3 : ℝ) ^ (-(κ₀ * (m₀ : ℝ))))⁻¹ + Cd ^ 2 * C₁ * C₂) +
        M ^ 2 * (3 : ℝ) ^ ((1 / 2 : ℝ) * ((m₀ : ℝ) + 2)) + 1 := by linarith
    have hCpos : 0 < 2 / ((1 / 2 : ℝ) ^ d / 4) ^ 2 * (K ^ 2 * M ^ 5 *
        ((3 : ℝ) ^ (-(κ₀ * (m₀ : ℝ))))⁻¹ + Cd ^ 2 * C₁ * C₂) +
        M ^ 2 * (3 : ℝ) ^ ((1 / 2 : ℝ) * ((m₀ : ℝ) + 2)) + 1 := by
      have : 0 ≤ 2 / ((1 / 2 : ℝ) ^ d / 4) ^ 2 * (K ^ 2 * M ^ 5 *
        ((3 : ℝ) ^ (-(κ₀ * (m₀ : ℝ))))⁻¹ + Cd ^ 2 * C₁ * C₂) := by positivity
      linarith
    exact ofReal_sq_le_mul_of_divCurl (by positivity) hCd hC₁ hC₂ (by positivity) hg hn0
      hgap.2 hsingle hXT hY hD2' hCA hCpos
  · have hle : ENNReal.ofReal ((a n - (b n)⁻¹) ^ 2) ≤ ENNReal.ofReal (M ^ 2) :=
      ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hn0 hnM 2)
    have hlast : ENNReal.ofReal ((3 : ℝ) ^ (-(κ₀ * ((n : ℝ) - ℓ)))) ≤ T := le_add_self
    have hB := sq_le_mul_rpow_of_lt_add (M := M) (m := m₀) (ℓ := ℓ) (n := n) hκ₀
      (by omega) (by omega)
    refine hle.trans ((ENNReal.ofReal_le_ofReal hB).trans ?_)
    rw [ENNReal.ofReal_mul (by positivity)]
    calc ENNReal.ofReal (M ^ 2 * (3 : ℝ) ^ ((1 / 2 : ℝ) * ((m₀ : ℝ) + 2))) *
          ENNReal.ofReal ((3 : ℝ) ^ (-(κ₀ * ((n : ℝ) - ℓ))))
        ≤ ENNReal.ofReal (M ^ 2 * (3 : ℝ) ^ ((1 / 2 : ℝ) * ((m₀ : ℝ) + 2))) * T :=
          mul_le_mul_right hlast _
      _ ≤ _ := by
          refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) T
          have : 0 ≤ 2 / ((1 / 2 : ℝ) ^ d / 4) ^ 2 * (K ^ 2 * M ^ 5 *
              ((3 : ℝ) ^ (-(κ₀ * (m₀ : ℝ))))⁻¹ + Cd ^ 2 * C₁ * C₂) := by positivity
          linarith

end LatticeHC

end
