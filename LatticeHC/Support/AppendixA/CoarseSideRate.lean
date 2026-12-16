import LatticeHC.Support.AppendixA.CoarseDefs

/-!
# The rate on cubes of general side

Scalar means of the coarse-grained matrices on triadic cubes with a geometric rate give the same
rate,
with a larger constant, on cubes of every side, by tiling a general cube with triadic ones and the
homogeneity of `A_□`, `B_□` (`p:coarse`).
-/

universe u

open MeasureTheory ProbabilityTheory Filter Topology LatticeProb Matrix
open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- Rescaling the conductances by `t > 0` rescales the coarse-grained matrix `A` of the triadic
cube by `t`. -/
lemma triadicA_smul {Ω : Type*} {c c' : Ω → Edge d → ℝ} (hc : ∀ ω e, 0 < c ω e)
    (hc' : ∀ ω e, 0 < c' ω e) {t : ℝ} (ht : 0 < t) (hct : ∀ ω e, c' ω e = t * c ω e)
    (n : ℕ) (ω : Ω) : triadicA c' hc' n ω = t • triadicA c hc n ω := by
  unfold triadicA
  rw [← coarseA_smul (c ω) 0 (3 ^ n) (fun e _ => hc ω e) ht]
  exact coarseA_congr _ _ fun e _ => hct ω e

/-- Rescaling the conductances by `t > 0` rescales the coarse-grained matrix `B` of the triadic
cube by `t⁻¹`. -/
lemma triadicB_smul {Ω : Type*} {c c' : Ω → Edge d → ℝ} (hc : ∀ ω e, 0 < c ω e)
    (hc' : ∀ ω e, 0 < c' ω e) {t : ℝ} (ht : 0 < t) (hct : ∀ ω e, c' ω e = t * c ω e)
    (n : ℕ) (ω : Ω) : triadicB c' hc' n ω = t⁻¹ • triadicB c hc n ω := by
  unfold triadicB
  rw [← coarseB_smul (c ω) 0 (3 ^ n) (fun e _ => hc ω e) ht]
  exact coarseB_congr _ _ fun e _ => hct ω e

/-- **Normalization** (Step 2 of the proof of `p:finite-range`): if `c' = t c` with `t > 0`,
then the means scale as `a'_n = t a_n`, `b'_n = t⁻¹ b_n` and the deviations as
`v'_k ≤ max(t, t⁻¹)² v_k`. Route: `coarseA_smul`, `coarseB_smul` on each `ω`, then
`integral_smul`; `‖t X‖ = t‖X‖`. -/
theorem normalized_means_deviation (hd : 1 ≤ d) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c c' : Ω → Edge d → ℝ} (hc : ∀ ω e, 0 < c ω e) (hc' : ∀ ω e, 0 < c' ω e) {t : ℝ}
    (ht : 0 < t) (hct : ∀ ω e, c' ω e = t * c ω e) {a b a' b' : ℕ → ℝ}
    (hab : ∀ n i j, ∫ ω, triadicA c hc n ω i j ∂μ = a n * (1 : Matrix (Fin d) (Fin d) ℝ) i j ∧
      ∫ ω, triadicB c hc n ω i j ∂μ = b n * (1 : Matrix (Fin d) (Fin d) ℝ) i j)
    (hab' : ∀ n i j, ∫ ω, triadicA c' hc' n ω i j ∂μ = a' n * (1 : Matrix (Fin d) (Fin d) ℝ) i j ∧
      ∫ ω, triadicB c' hc' n ω i j ∂μ = b' n * (1 : Matrix (Fin d) (Fin d) ℝ) i j) :
    (∀ n, a' n = t * a n ∧ b' n = t⁻¹ * b n) ∧
      ∀ k, coarseDeviation μ c' hc' a' b' k ≤
        ENNReal.ofReal (max t t⁻¹ ^ 2) * coarseDeviation μ c hc a b k := by
  have hA := triadicA_smul hc hc' ht hct
  have hB := triadicB_smul hc hc' ht hct
  have hmean : ∀ n, a' n = t * a n ∧ b' n = t⁻¹ * b n := by
    intro n
    have h1 := hab' n ⟨0, hd⟩ ⟨0, hd⟩
    have h2 := hab n ⟨0, hd⟩ ⟨0, hd⟩
    simp only [hA, hB, Matrix.smul_apply, smul_eq_mul, integral_const_mul,
      Matrix.one_apply_eq, mul_one] at h1 h2
    rw [h2.1] at h1
    rw [h2.2] at h1
    exact ⟨h1.1.symm, h1.2.symm⟩
  refine ⟨hmean, fun k => ?_⟩
  unfold coarseDeviation
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ω => ?_
  have hX : ‖triadicA c' hc' k ω - a' k • (1 : Matrix (Fin d) (Fin d) ℝ)‖ =
      t * ‖triadicA c hc k ω - a k • (1 : Matrix (Fin d) (Fin d) ℝ)‖ := by
    have : triadicA c' hc' k ω - a' k • (1 : Matrix (Fin d) (Fin d) ℝ) =
        t • (triadicA c hc k ω - a k • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
      rw [hA, (hmean k).1, smul_sub, mul_smul]
    rw [this, norm_smul, Real.norm_of_nonneg ht.le]
  have hY : ‖triadicB c' hc' k ω - b' k • (1 : Matrix (Fin d) (Fin d) ℝ)‖ =
      t⁻¹ * ‖triadicB c hc k ω - b k • (1 : Matrix (Fin d) (Fin d) ℝ)‖ := by
    have : triadicB c' hc' k ω - b' k • (1 : Matrix (Fin d) (Fin d) ℝ) =
        t⁻¹ • (triadicB c hc k ω - b k • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
      rw [hB, (hmean k).2, smul_sub, mul_smul]
    rw [this, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht.le)]
  rw [hX, hY]
  set x := ‖triadicA c hc k ω - a k • (1 : Matrix (Fin d) (Fin d) ℝ)‖ with hx
  set y := ‖triadicB c hc k ω - b k • (1 : Matrix (Fin d) (Fin d) ℝ)‖ with hy
  have hm0 : 0 ≤ max t t⁻¹ := le_max_of_le_left ht.le
  have hs0 : 0 ≤ max x y := le_max_of_le_left (norm_nonneg _)
  have hle : max (t * x) (t⁻¹ * y) ≤ max t t⁻¹ * max x y :=
    max_le
      (mul_le_mul (le_max_left _ _) (le_max_left _ _) (norm_nonneg _) hm0)
      (mul_le_mul (le_max_right _ _) (le_max_right _ _) (norm_nonneg _) hm0)
  calc ENNReal.ofReal (max (t * x) (t⁻¹ * y)) ^ 2
      ≤ ENNReal.ofReal (max t t⁻¹ * max x y) ^ 2 :=
        pow_le_pow_left' (ENNReal.ofReal_le_ofReal hle) 2
    _ = ENNReal.ofReal (max t t⁻¹ ^ 2) * ENNReal.ofReal (max x y) ^ 2 := by
        rw [ENNReal.ofReal_mul hm0, mul_pow, ENNReal.ofReal_pow hm0]

/-- For `L ≥ 1` there is a power `3^k ≤ L` with `3^k / L ≤ L^{-κ/(1+κ)}` and
`3^{-κ k} ≤ 3^κ L^{-κ/(1+κ)}`: take `k = ⌊log₃ L / (1+κ)⌋₊`. -/
private lemma exists_triadic_scale {κ : ℝ} (hκ : 0 < κ) {L : ℕ} (hL : 1 ≤ L) :
    ∃ k : ℕ, 3 ^ k ≤ L ∧ ((3 ^ k : ℕ) : ℝ) / L ≤ (L : ℝ) ^ (-(κ / (1 + κ))) ∧
      (3 : ℝ) ^ (-(κ * k)) ≤ (3 : ℝ) ^ κ * (L : ℝ) ^ (-(κ / (1 + κ))) := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  obtain ⟨ℓ, hℓ0, hLe⟩ : ∃ ℓ : ℝ, 0 ≤ ℓ ∧ (L : ℝ) = (3 : ℝ) ^ ℓ :=
    ⟨Real.logb 3 L, Real.logb_nonneg (by norm_num) (by exact_mod_cast hL),
      (Real.rpow_logb (by norm_num) (by norm_num) hLpos).symm⟩
  have h1κ : 0 < 1 + κ := by linarith
  have hx0 : 0 ≤ ℓ / (1 + κ) := div_nonneg hℓ0 h1κ.le
  have hkx : ((⌊ℓ / (1 + κ)⌋₊ : ℕ) : ℝ) ≤ ℓ / (1 + κ) := Nat.floor_le hx0
  have hxk : ℓ / (1 + κ) < ((⌊ℓ / (1 + κ)⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
  have hxℓ : ℓ / (1 + κ) ≤ ℓ := div_le_self hℓ0 (by linarith)
  have hℓx : ℓ - ℓ / (1 + κ) = -(-(κ * (ℓ / (1 + κ)))) := by field_simp; ring
  have hrho : (L : ℝ) ^ (-(κ / (1 + κ))) = (3 : ℝ) ^ (-(κ * (ℓ / (1 + κ)))) := by
    rw [hLe, ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  refine ⟨⌊ℓ / (1 + κ)⌋₊, ?_, ?_, ?_⟩
  · have : (3 : ℝ) ^ ⌊ℓ / (1 + κ)⌋₊ ≤ L := by
      rw [hLe, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (hkx.trans hxℓ)
    exact_mod_cast this
  · rw [hrho, hLe, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
      ← Real.rpow_sub (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    linarith
  · rw [hrho, ← Real.rpow_add (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have := mul_le_mul_of_nonneg_left hxk.le hκ.le
    linarith

/-- If `b ≤ D⁻¹ + e` with `b, D > 0`, then `D - D² e ≤ b⁻¹`. -/
private lemma sub_sq_mul_le_inv {b D e : ℝ} (hb : 0 < b) (hD : 0 < D) (hbe : b ≤ D⁻¹ + e) :
    D - D ^ 2 * e ≤ b⁻¹ := by
  by_cases h : D - D ^ 2 * e ≤ 0
  · exact h.trans (inv_nonneg.2 hb.le)
  · replace h := not_le.1 h
    have h1 : b * (D - D ^ 2 * e) ≤ 1 := by
      calc b * (D - D ^ 2 * e) ≤ (D⁻¹ + e) * (D - D ^ 2 * e) :=
            mul_le_mul_of_nonneg_right hbe h.le
        _ = 1 - (D * e) ^ 2 := by field_simp; ring
        _ ≤ 1 := by nlinarith [sq_nonneg (D * e)]
    rw [le_inv_comm₀ h hb, inv_eq_one_div, le_div_iff₀ h]
    simpa [mul_comm] using h1

/-- A quantity squeezed between `D - D² e` and `D + e`, with `0 < D ≤ M`, `1 ≤ M` and `e ≥ 0`,
is within `M² e` of `D`. -/
private lemma abs_sub_le_of_squeeze {X D e M : ℝ} (hD : 0 < D) (hDM : D ≤ M) (hM : 1 ≤ M)
    (he : 0 ≤ e) (hlo : D - D ^ 2 * e ≤ X) (hhi : X ≤ D + e) : |X - D| ≤ M ^ 2 * e := by
  have h1 : D ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hD.le hDM 2
  have h2 : 1 ≤ M ^ 2 := one_le_pow₀ hM
  rw [abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right h1 he]
  · nlinarith [mul_le_mul_of_nonneg_right h2 he]

/-- **From the triadic rate to every side** (pure real analysis). If the sequences `a, b`
satisfy the bounds of `exists_coarse_means`, the comparison `a(L) ≤ a(m) + (d m/L) M`,
`b(L) ≤ b(m) + (d m/L) M` of `mean_le_of_tiles`, and `a(3^n) ≤ D + C₁ 3^{-κ n}`,
`b(3^n) ≤ D⁻¹ + C₁ 3^{-κ n}`, then `|a(L) - D| + |b(L)⁻¹ - D| ≤ C L^{-κ/(1+κ)}` with
`C = C(d, M, κ, C₁)`. Route: `m = 3^k` with `k = ⌊log₃ L/(1+κ)⌋₊`, so `m ≤ L^{1/(1+κ)} < 3m`:
`m/L ≤ L^{-κ/(1+κ)}` and `3^{-κ k} ≤ 3^κ L^{-κ/(1+κ)}`, giving
`a(L) - D, b(L) - D⁻¹ ≤ (3^κ C₁ + d M) L^{-κ/(1+κ)}`; the lower bounds follow from
`a(L) b(L) ≥ 1` (`a(L) ≥ 1/b(L) ≥ D - D²(b(L) - D⁻¹)`, and `b(L)⁻¹ ≤ a(L)`), with `D ≤ M`. -/
theorem side_rate_arith {M κ C₁ : ℝ} (hM : 1 ≤ M) (hκ : 0 < κ) (hC₁ : 0 ≤ C₁) :
    ∃ C : ℝ, ∀ {a b : ℕ → ℝ},
      (∀ L : ℕ, 1 ≤ L → M⁻¹ ≤ a L ∧ a L ≤ M ∧ M⁻¹ ≤ b L ∧ b L ≤ M ∧ 1 ≤ a L * b L) →
      (∀ m L : ℕ, 1 ≤ m → m ≤ L → a L ≤ a m + d * m / L * M ∧ b L ≤ b m + d * m / L * M) →
      ∀ {D : ℝ}, M⁻¹ ≤ D → D ≤ M →
      (∀ n : ℕ, a (3 ^ n) ≤ D + C₁ * (3 : ℝ) ^ (-(κ * n))) →
      (∀ n : ℕ, b (3 ^ n) ≤ D⁻¹ + C₁ * (3 : ℝ) ^ (-(κ * n))) →
      ∀ L : ℕ, 1 ≤ L → |a L - D| ≤ C * (L : ℝ) ^ (-(κ / (1 + κ))) ∧
        |(b L)⁻¹ - D| ≤ C * (L : ℝ) ^ (-(κ / (1 + κ))) := by
  refine ⟨M ^ 2 * (3 ^ κ * C₁ + d * M), ?_⟩
  intro a b hbd hcmp D hDl hDu ha hb L hL
  have hMpos : 0 < M := lt_of_lt_of_le one_pos hM
  have hD : 0 < D := lt_of_lt_of_le (inv_pos.2 hMpos) hDl
  obtain ⟨k, hkL, hk1, hk2⟩ := exists_triadic_scale hκ hL
  have hm1 : 1 ≤ 3 ^ k := Nat.one_le_pow _ _ (by norm_num)
  obtain ⟨hcmpa, hcmpb⟩ := hcmp (3 ^ k) L hm1 hkL
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hρ : 0 ≤ (L : ℝ) ^ (-(κ / (1 + κ))) := (Real.rpow_pos_of_pos hLpos _).le
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hdM : 0 ≤ (d : ℝ) * M := mul_nonneg hd0 hMpos.le
  have h3κ : 0 ≤ (3 : ℝ) ^ κ := (Real.rpow_pos_of_pos (by norm_num) _).le
  have hcomp : (d : ℝ) * ((3 ^ k : ℕ) : ℝ) / L * M ≤ d * M * (L : ℝ) ^ (-(κ / (1 + κ))) := by
    have : (d : ℝ) * ((3 ^ k : ℕ) : ℝ) / L * M = d * M * (((3 ^ k : ℕ) : ℝ) / L) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hk1 hdM
  have hC₁le : C₁ * (3 : ℝ) ^ (-(κ * k)) ≤ C₁ * ((3 : ℝ) ^ κ * (L : ℝ) ^ (-(κ / (1 + κ)))) :=
    mul_le_mul_of_nonneg_left hk2 hC₁
  set e := (3 ^ κ * C₁ + d * M) * (L : ℝ) ^ (-(κ / (1 + κ))) with he_def
  have he : 0 ≤ e := mul_nonneg (add_nonneg (mul_nonneg h3κ hC₁) hdM) hρ
  have haL : a L ≤ D + e := by
    have := ha k
    rw [he_def]
    linarith
  have hbL : b L ≤ D⁻¹ + e := by
    have := hb k
    rw [he_def]
    linarith
  have hb0 : 0 < b L := lt_of_lt_of_le (inv_pos.2 hMpos) (hbd L hL).2.2.1
  have hbinv_le : (b L)⁻¹ ≤ a L := by
    rw [inv_le_comm₀ hb0 (lt_of_lt_of_le (inv_pos.2 hMpos) (hbd L hL).1), inv_eq_one_div,
      div_le_iff₀ (lt_of_lt_of_le (inv_pos.2 hMpos) (hbd L hL).1)]
    simpa [mul_comm] using (hbd L hL).2.2.2.2
  have hlo : D - D ^ 2 * e ≤ (b L)⁻¹ := sub_sq_mul_le_inv hb0 hD hbL
  have hfin : M ^ 2 * e = M ^ 2 * (3 ^ κ * C₁ + d * M) * (L : ℝ) ^ (-(κ / (1 + κ))) := by
    rw [he_def]
    ring
  rw [← hfin]
  exact ⟨abs_sub_le_of_squeeze hD hDu hM he (hlo.trans hbinv_le) haL,
    abs_sub_le_of_squeeze hD hDu hM he hlo (hbinv_le.trans haL)⟩

end LatticeHC

end
