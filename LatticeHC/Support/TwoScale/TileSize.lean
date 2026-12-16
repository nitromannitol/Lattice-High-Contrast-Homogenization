import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The tile size

Step 4 of the proof of `e:general-dirichlet` and
`e:general-bracket`: for `κ > 0` and `L ≥ 2` there is `2 ≤ r ≤ L` with `r/L ≤ 2 L^{−κ/(1+κ)}` and
`r^{−κ} ≤ 2^κ L^{−κ/(1+κ)}`. It also collects the elementary comparisons of the rates `L^{−θ}`,
`θ = min(1/2, κ/(1+κ))`, and the arithmetic shared by the bracket and Dirichlet rates.
-/

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- **The tile size** (Step 4 of the proof of `e:general-dirichlet` and `e:general-bracket`):
for `κ > 0` and every integer `L ≥ 2` there is an integer `2 ≤ r ≤ L` with `r/L ≤ 2 L^{−κ/(1+κ)}`
and `r^{−κ} ≤ 2^κ L^{−κ/(1+κ)}` (take `r = max 2 ⌊L^{1/(1+κ)}⌋`, so that the two errors `r/L` and
`r^{−κ}` of the two-scale expansion balance). -/
theorem exists_tile_size {κ : ℝ} (hκ : 0 < κ) (L : ℕ) (hL : 2 ≤ L) :
    ∃ r : ℕ, 2 ≤ r ∧ r ≤ L ∧ (r : ℝ) / L ≤ 2 * (L : ℝ) ^ (-(κ / (1 + κ))) ∧
      (r : ℝ) ^ (-κ) ≤ 2 ^ κ * (L : ℝ) ^ (-(κ / (1 + κ))) := by
  have h1κ : 0 < 1 + κ := by linarith
  have ha0 : 0 < 1 / (1 + κ) := by positivity
  have ha1 : 1 / (1 + κ) ≤ 1 := by rw [div_le_one h1κ]; linarith
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hL0 : (0 : ℝ) < L := by linarith
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (L : ℝ) ^ (1 / (1 + κ)) := ⟨_, rfl⟩
  have hx1 : 1 ≤ x := hx ▸ Real.one_le_rpow hLr ha0.le
  have hxL : x ≤ L := hx ▸ Real.rpow_le_self_of_one_le hLr ha1
  have hexp1 : 1 / (1 + κ) - 1 = -(κ / (1 + κ)) := by field_simp; ring
  have hexp2 : 1 / (1 + κ) * (-κ) = -(κ / (1 + κ)) := by field_simp
  have hxL' : x / L = (L : ℝ) ^ (-(κ / (1 + κ))) := by
    rw [← hexp1, Real.rpow_sub hL0, Real.rpow_one, hx]
  have hxκ : x ^ (-κ) = (L : ℝ) ^ (-(κ / (1 + κ))) := by
    rw [← hexp2, Real.rpow_mul hL0.le, hx]
  refine ⟨max 2 ⌊x⌋₊, le_max_left _ _, max_le hL (Nat.floor_le_of_le hxL), ?_, ?_⟩
  · have hr : ((max 2 ⌊x⌋₊ : ℕ) : ℝ) ≤ 2 * x := by
      rw [Nat.cast_max]
      exact max_le (by norm_num; linarith) ((Nat.floor_le (by linarith)).trans (by linarith))
    calc ((max 2 ⌊x⌋₊ : ℕ) : ℝ) / L ≤ 2 * x / L := by gcongr
      _ = 2 * (L : ℝ) ^ (-(κ / (1 + κ))) := by rw [mul_div_assoc, hxL']
  · have hr : x / 2 ≤ ((max 2 ⌊x⌋₊ : ℕ) : ℝ) := by
      rw [Nat.cast_max]
      rcases lt_or_ge x 2 with h | h
      · exact le_max_of_le_left (by norm_num; linarith)
      · refine le_max_of_le_right ?_
        have := Nat.sub_one_lt_floor x
        linarith
    calc ((max 2 ⌊x⌋₊ : ℕ) : ℝ) ^ (-κ) ≤ (x / 2) ^ (-κ) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) hr (by linarith)
      _ = 2 ^ κ * (L : ℝ) ^ (-(κ / (1 + κ))) := by
          rw [Real.div_rpow (by linarith) (by norm_num), hxκ,
            Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) κ]
          field_simp

/-- For `L ≥ 1` the rates `L^{-κ/(1+κ)}`, `1/√L` and `1/L` are all at most `L^{-θ}`, and `1/L` is
at most `L^{-θ/3}`, where `θ = min(1/2, κ/(1+κ))`. -/
theorem rpow_rates_le_rpow_neg_theta {κ L : ℝ} (hL : 1 ≤ L) :
    L ^ (-(κ / (1 + κ))) ≤ L ^ (-min (1 / 2) (κ / (1 + κ))) ∧
    1 / Real.sqrt L ≤ L ^ (-min (1 / 2) (κ / (1 + κ))) ∧
    1 / L ≤ L ^ (-min (1 / 2) (κ / (1 + κ))) ∧
    1 / L ≤ L ^ (-(min (1 / 2) (κ / (1 + κ)) / 3)) := by
  have hL0 : 0 < L := by linarith
  have hθ1 : min (1 / 2) (κ / (1 + κ)) ≤ κ / (1 + κ) := min_le_right _ _
  have hθ2 : min (1 / 2) (κ / (1 + κ)) ≤ 1 / 2 := min_le_left _ _
  have hsqrt : 1 / Real.sqrt L = L ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg hL0.le, one_div]
  have hinv : 1 / L = L ^ (-(1 : ℝ)) := by
    rw [Real.rpow_neg hL0.le, Real.rpow_one, one_div]
  refine ⟨Real.rpow_le_rpow_of_exponent_le hL (neg_le_neg hθ1), ?_, ?_, ?_⟩
  · rw [hsqrt]
    exact Real.rpow_le_rpow_of_exponent_le hL (neg_le_neg hθ2)
  · rw [hinv]
    exact Real.rpow_le_rpow_of_exponent_le hL (neg_le_neg (hθ2.trans (by norm_num)))
  · rw [hinv]
    exact Real.rpow_le_rpow_of_exponent_le hL (neg_le_neg (by linarith))

/-- If `x ≤ 2t`, `y ≤ t` and `e ≤ t₂ t` then `x + y + C_rate e ≤ (3 + t₂ C_rate) t` for
`C_rate ≥ 0`: the three tile errors `r/L`, `1/√L` (or `1/L`) and `C_rate r^{−κ}` add up to a
constant multiple of `t`. -/
theorem tile_errors_add_le {Crate x y e t t₂ : ℝ} (hCrate : 0 ≤ Crate) (hx : x ≤ 2 * t)
    (hy : y ≤ t) (he : e ≤ t₂ * t) : x + y + Crate * e ≤ (3 + t₂ * Crate) * t := by
  have hCe : Crate * e ≤ Crate * (t₂ * t) := mul_le_mul_of_nonneg_left he hCrate
  have h : Crate * (t₂ * t) = t₂ * Crate * t := by ring
  linarith

/-- If `C, a ≥ 0`, `D > 0` and `D⁻¹ ≤ M` then `(C a / D + a)² ≤ a² (C M + 1)²`: the constant
`K + a` with `K = C a / D` of the homogenized discrete solution is controlled by `D⁻¹ ≤ M`. -/
theorem sq_div_add_le_mul_sq {C a D M : ℝ} (hC : 0 ≤ C) (ha : 0 ≤ a) (hD : 0 < D)
    (hDinv : D⁻¹ ≤ M) : (C * a / D + a) ^ 2 ≤ a ^ 2 * (C * M + 1) ^ 2 := by
  have hK : C * a / D + a = a * (C * D⁻¹ + 1) := by
    rw [div_eq_mul_inv]; ring
  have hK0 : 0 ≤ C * a / D + a := by positivity
  have hK2 : C * a / D + a ≤ a * (C * M + 1) := by
    rw [hK]
    exact mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left hDinv hC]) ha
  have := pow_le_pow_left₀ hK0 hK2 2
  rwa [mul_pow] at this

end LatticeHC

end
