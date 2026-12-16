import LatticeHC.Support.AppendixA.CoarseDefs

/-!
# Entry into the small-gap regime and the first recursion

From the weak-norm bound, a scale at which the gap `a_n - b_n⁻¹` is below `ε/M` exists after
`r_R + N₀` steps (the pigeonhole of Step 4), and the first recursion of Step 5 of the proof of
`p:finite-range`.
-/

universe u

open MeasureTheory ProbabilityTheory Filter Topology LatticeProb Matrix
open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- The cube of the cube root: `(x ^ (1/3)) ^ 3 = x` for `x ≥ 0`. -/
private lemma rpow_third_pow_three {x : ℝ} (hx : 0 ≤ x) : (x ^ ((1 : ℝ) / 3)) ^ 3 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

/-- The square of the cube root: `(x ^ (1/3)) ^ 2 = x ^ (2/3)` for `x ≥ 0`. -/
private lemma rpow_third_sq {x : ℝ} (hx : 0 ≤ x) :
    (x ^ ((1 : ℝ) / 3)) ^ 2 = x ^ ((2 : ℝ) / 3) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

/-- `3 ^ (-(κ m)) = (3 ^ (-κ)) ^ m` for a natural number `m`. -/
private lemma three_rpow_neg_mul_natCast (κ : ℝ) (m : ℕ) :
    (3 : ℝ) ^ (-(κ * m)) = ((3 : ℝ) ^ (-κ)) ^ m := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  congr 1
  ring

/-- For `k ≤ n`, `3 ^ (-(κ (n - k))) = (3 ^ (-κ)) ^ (n - k)`. -/
private lemma three_rpow_neg_mul_sub (κ : ℝ) {k n : ℕ} (h : k ≤ n) :
    (3 : ℝ) ^ (-(κ * ((n : ℝ) - k))) = ((3 : ℝ) ^ (-κ)) ^ (n - k) := by
  rw [← three_rpow_neg_mul_natCast, Nat.cast_sub h]

/-- `3 ^ (-(κ j / 2)) = (3 ^ (-(κ / 2))) ^ j` for a natural number `j`. -/
private lemma three_rpow_half_eq_pow (κ : ℝ) (j : ℕ) :
    (3 : ℝ) ^ (-(κ * j / 2)) = ((3 : ℝ) ^ (-(κ / 2))) ^ j := by
  rw [← three_rpow_neg_mul_natCast]
  congr 1
  ring

/-- `(3 ^ (-(κ j / 2))) ^ 2 = (3 ^ (-κ)) ^ j` for a natural number `j`. -/
private lemma three_rpow_half_sq (κ : ℝ) (j : ℕ) :
    ((3 : ℝ) ^ (-(κ * j / 2))) ^ 2 = ((3 : ℝ) ^ (-κ)) ^ j := by
  rw [← three_rpow_neg_mul_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  congr 1
  push_cast
  ring

/-- A geometric tail: for `0 ≤ ρ < 1` and `b ≤ n + 1`,
`∑_{k ∈ [a, b)} ρ ^ (n - k) ≤ ρ ^ (n + 1 - b) / (1 - ρ)`. -/
private lemma sum_Ico_pow_sub_le {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (a b n : ℕ)
    (hbn : b ≤ n + 1) :
    ∑ k ∈ Finset.Ico a b, ρ ^ (n - k) ≤ ρ ^ (n + 1 - b) / (1 - ρ) := by
  rw [Finset.sum_Ico_reflect (fun i => ρ ^ i) a hbn]
  exact geom_sum_Ico_le_of_lt_one h0 h1

/-- **Step 4: the pigeonhole.** A nonincreasing sequence `δ` in `[0, M]` satisfying
`δ_n ≤ K((δ_{n-2j} - δ_n)^{1/3} + 3^{-κ₀ j/2})` for all `j ≥ 2`, `n ≥ r + 2j`, comes below `ε` at
some scale `n₀ ∈ [r, r + N]`, with `N = N(κ₀, M, K, ε)` independent of `r` and `δ`. Route (Step 4 of
the proof of `p:finite-range`, AK25 Lemma 3.4): fix `j ≥ 2` with `K 3^{-κ₀ j/2} ≤ ε/2`; if `δ > ε`
on `[r, r+N]` each block of length `2j` drops `δ` by at least `(ε/2K)³`, contradicting
`0 ≤ δ ≤ M` for `N` large. -/
theorem exists_scale_small_gap (κ₀ M K ε : ℝ) (hκ₀ : 0 < κ₀) (hK : 0 < K)
    (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (r : ℕ) (δ : ℕ → ℝ), Antitone δ → (∀ n, 0 ≤ δ n) → (∀ n, δ n ≤ M) →
      (∀ j : ℕ, 2 ≤ j → ∀ n : ℕ, r + 2 * j ≤ n →
        δ n ≤ K * ((δ (n - 2 * j) - δ n) ^ ((1 : ℝ) / 3) + (3 : ℝ) ^ (-(κ₀ * j / 2)))) →
      ∃ n₀ : ℕ, r ≤ n₀ ∧ n₀ ≤ r + N ∧ δ n₀ ≤ ε := by
  have hb0 : 0 < (3 : ℝ) ^ (-(κ₀ / 2)) := Real.rpow_pos_of_pos (by norm_num) _
  have hb1 : (3 : ℝ) ^ (-(κ₀ / 2)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  obtain ⟨j₀, hj₀⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (2 * K) by positivity) hb1
  obtain ⟨j, hj2, hjs⟩ : ∃ j : ℕ, 2 ≤ j ∧ K * (3 : ℝ) ^ (-(κ₀ * j / 2)) ≤ ε / 2 := by
    refine ⟨max j₀ 2, le_max_right _ _, ?_⟩
    rw [three_rpow_half_eq_pow]
    have h1 : ((3 : ℝ) ^ (-(κ₀ / 2))) ^ (max j₀ 2) ≤ ((3 : ℝ) ^ (-(κ₀ / 2))) ^ j₀ :=
      pow_le_pow_of_le_one hb0.le hb1.le (le_max_left _ _)
    calc K * ((3 : ℝ) ^ (-(κ₀ / 2))) ^ (max j₀ 2) ≤ K * (ε / (2 * K)) :=
          mul_le_mul_of_nonneg_left (h1.trans hj₀.le) hK.le
      _ = ε / 2 := by field_simp
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = (ε / (2 * K)) ^ 3 := ⟨_, rfl⟩
  have hη : 0 < η := by rw [hηdef]; positivity
  obtain ⟨m, hm⟩ := exists_nat_gt (M / η)
  refine ⟨2 * j * m, fun r δ hanti h0 hMb hrec => ?_⟩
  by_contra hcon
  push Not at hcon
  have key : ∀ i : ℕ, i ≤ m → δ (r + 2 * j * i) ≤ M - i * η := by
    intro i
    induction i with
    | zero => intro _; simpa using hMb r
    | succ i ih =>
      intro hi
      have ih' := ih (by omega)
      have e1 : 2 * j * (i + 1) = 2 * j * i + 2 * j := by ring
      have hle : 2 * j * (i + 1) ≤ 2 * j * m := Nat.mul_le_mul_left _ hi
      have h1 := hrec j hj2 (r + 2 * j * (i + 1)) (by omega)
      have e2 : r + 2 * j * (i + 1) - 2 * j = r + 2 * j * i := by omega
      rw [e2] at h1
      have hε : ε < δ (r + 2 * j * (i + 1)) := hcon _ (by omega) (by omega)
      obtain ⟨x, hx⟩ : ∃ x : ℝ, x = δ (r + 2 * j * i) - δ (r + 2 * j * (i + 1)) := ⟨_, rfl⟩
      have hx0 : 0 ≤ x := by rw [hx]; exact sub_nonneg.2 (hanti (by omega))
      rw [← hx] at h1
      have h3 : ε < K * x ^ ((1 : ℝ) / 3) + K * (3 : ℝ) ^ (-(κ₀ * j / 2)) := by
        rw [← mul_add]; exact lt_of_lt_of_le hε h1
      have h2 : ε / (2 * K) < x ^ ((1 : ℝ) / 3) := by
        rw [div_lt_iff₀ (by positivity)]
        linarith
      have h4 : η < x := by
        have := pow_lt_pow_left₀ h2 (by positivity) (show 3 ≠ 0 by norm_num)
        rw [rpow_third_pow_three hx0, ← hηdef] at this
        exact this
      push_cast
      linarith
  have hfin := key m le_rfl
  have h0m := h0 (r + 2 * j * m)
  have hMη : M < m * η := by rwa [div_lt_iff₀ hη] at hm
  linarith

/-- Real-valued form of the recursion from the weak-norm input: the deviations are real numbers
`w k`, and the weak input is an inequality between reals. -/
private lemma recursion_of_weak_one_real {κ₀ θ C K V M : ℝ} (hκ₀ : 0 < κ₀) (hκθ : κ₀ ≤ θ)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hV : 0 ≤ V) (hM : 0 < M) :
    ∃ K₁ : ℝ, 0 < K₁ ∧ ∀ (r₀ r : ℕ), r₀ ≤ r → ∀ (δ w : ℕ → ℝ), Antitone δ →
      (∀ n, 0 ≤ δ n) → (∀ n, δ n ≤ M) → (∀ k, 0 ≤ w k) → (∀ k, w k ≤ V) →
      (∀ ℓ k : ℕ, r ≤ ℓ → ℓ ≤ k →
        w k ≤ K * ((3 : ℝ) ^ (-(θ * ((k : ℝ) - ℓ))) + (δ ℓ - δ k) ^ ((2 : ℝ) / 3))) →
      (∀ n : ℕ, r₀ + 4 ≤ n → δ n ^ 2 ≤ C *
        (∑ k ∈ Finset.Icc r₀ n, (3 : ℝ) ^ (-(κ₀ * ((n : ℝ) - k))) * (w k + (δ k - δ n)) +
          (3 : ℝ) ^ (-(κ₀ * ((n : ℝ) - r₀))))) →
      ∀ j : ℕ, 2 ≤ j → ∀ n : ℕ, r + 2 * j ≤ n →
        δ n ≤ K₁ * ((δ (n - 2 * j) - δ n) ^ ((1 : ℝ) / 3) + (3 : ℝ) ^ (-(κ₀ * j / 2))) := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = (3 : ℝ) ^ (-κ₀) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; exact Real.rpow_pos_of_pos (by norm_num) _
  have hρ1 : ρ < 1 := by
    rw [hρ]; exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h1ρ : 0 < 1 - ρ := sub_pos.2 hρ1
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = 1 / (1 - ρ) := ⟨_, rfl⟩
  have hG0 : 0 < G := by rw [hG]; positivity
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = C * (G * (K + V + M) + 1) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = C * (G * (K + 1 + M)) := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by rw [hP]; positivity
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  refine ⟨1 + P + Q, by positivity, ?_⟩
  intro r₀ r hr δ w hanti hδ0 hδM hw0 hwV hvar hweak j hj n hn
  obtain ⟨ℓ, hnℓ⟩ : ∃ ℓ : ℕ, n = ℓ + 2 * j := ⟨n - 2 * j, by omega⟩
  have hrℓ : r ≤ ℓ := by omega
  have e0 : n - 2 * j = ℓ := by omega
  rw [e0]
  have hxn : 0 ≤ δ ℓ - δ n := sub_nonneg.2 (hanti (by omega))
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (δ ℓ - δ n) ^ ((1 : ℝ) / 3) := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := by rw [hy]; exact Real.rpow_nonneg hxn _
  have hy3 : y ^ 3 = δ ℓ - δ n := by rw [hy]; exact rpow_third_pow_three hxn
  have hy2 : y ^ 2 = (δ ℓ - δ n) ^ ((2 : ℝ) / 3) := by rw [hy]; exact rpow_third_sq hxn
  have hxM : δ ℓ - δ n ≤ M := by linarith [hδM ℓ, hδ0 n]
  have hyM : y ≤ 1 + M := by
    by_contra hcon
    have hy1 : 1 ≤ y := by linarith [not_le.1 hcon]
    have h11 : 1 ≤ y * y := one_le_mul_of_one_le_of_one_le hy1 hy1
    have h12 : y ≤ y ^ 3 :=
      calc y = y * 1 := (mul_one y).symm
        _ ≤ y * (y * y) := mul_le_mul_of_nonneg_left h11 hy0
        _ = y ^ 3 := by ring
    linarith [not_le.1 hcon]
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (3 : ℝ) ^ (-(κ₀ * j / 2)) := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; exact Real.rpow_pos_of_pos (by norm_num) _
  have hs2 : s ^ 2 = ρ ^ j := by rw [hs, hρ]; exact three_rpow_half_sq κ₀ j
  -- the terms of the sum over `[ℓ + j, n]`
  have htop : ∀ k ∈ Finset.Ico (ℓ + j) (n + 1),
      (3 : ℝ) ^ (-(κ₀ * ((n : ℝ) - k))) * (w k + (δ k - δ n)) ≤
        ρ ^ (n - k) * (K * s ^ 2 + (K + 1 + M) * y ^ 2) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    rw [three_rpow_neg_mul_sub κ₀ (by omega : k ≤ n), ← hρ]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hρ0.le _)
    have hℓk : ℓ ≤ k := by omega
    have hkj : (j : ℝ) ≤ (k : ℝ) - ℓ := by
      have : ((ℓ + j : ℕ) : ℝ) ≤ k := by exact_mod_cast (by omega : ℓ + j ≤ k)
      push_cast at this
      linarith
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hpow : (3 : ℝ) ^ (-(θ * ((k : ℝ) - ℓ))) ≤ s ^ 2 := by
      rw [hs2, hρ, ← three_rpow_neg_mul_natCast]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have h1 : κ₀ * j ≤ θ * j := mul_le_mul_of_nonneg_right hκθ hj0
      have h2 : θ * j ≤ θ * ((k : ℝ) - ℓ) :=
        mul_le_mul_of_nonneg_left hkj (hκ₀.le.trans hκθ)
      linarith
    have hgap : (δ ℓ - δ k) ^ ((2 : ℝ) / 3) ≤ y ^ 2 := by
      rw [hy2]
      exact Real.rpow_le_rpow (sub_nonneg.2 (hanti hℓk))
        (by linarith [hanti (by omega : k ≤ n)]) (by norm_num)
    have hwk : w k ≤ K * (s ^ 2 + y ^ 2) :=
      (hvar ℓ k hrℓ hℓk).trans (mul_le_mul_of_nonneg_left (add_le_add hpow hgap) hK)
    have hdk : δ k - δ n ≤ (1 + M) * y ^ 2 :=
      calc δ k - δ n ≤ δ ℓ - δ n := by linarith [hanti hℓk]
        _ = y * y ^ 2 := by rw [← hy3]; ring
        _ ≤ (1 + M) * y ^ 2 := mul_le_mul_of_nonneg_right hyM (sq_nonneg y)
    calc w k + (δ k - δ n) ≤ K * (s ^ 2 + y ^ 2) + (1 + M) * y ^ 2 := add_le_add hwk hdk
      _ = K * s ^ 2 + (K + 1 + M) * y ^ 2 := by ring
  -- the terms of the sum over `[r₀, ℓ + j)`
  have hrest : ∀ k ∈ Finset.Ico r₀ (ℓ + j),
      (3 : ℝ) ^ (-(κ₀ * ((n : ℝ) - k))) * (w k + (δ k - δ n)) ≤ ρ ^ (n - k) * (V + M) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    rw [three_rpow_neg_mul_sub κ₀ (by omega : k ≤ n), ← hρ]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hρ0.le _)
    linarith [hwV k, hδM k, hδ0 n]
  have hsplit : ∑ k ∈ Finset.Icc r₀ n, (3 : ℝ) ^ (-(κ₀ * ((n : ℝ) - k))) * (w k + (δ k - δ n)) =
      ∑ k ∈ Finset.Ico r₀ (ℓ + j), (3 : ℝ) ^ (-(κ₀ * ((n : ℝ) - k))) * (w k + (δ k - δ n)) +
      ∑ k ∈ Finset.Ico (ℓ + j) (n + 1),
        (3 : ℝ) ^ (-(κ₀ * ((n : ℝ) - k))) * (w k + (δ k - δ n)) := by
    rw [← Finset.Ico_add_one_right_eq_Icc,
      Finset.sum_Ico_consecutive _ (by omega : r₀ ≤ ℓ + j) (by omega : ℓ + j ≤ n + 1)]
  have hTnn : 0 ≤ K * s ^ 2 + (K + 1 + M) * y ^ 2 := by positivity
  have hStop : ∑ k ∈ Finset.Ico (ℓ + j) (n + 1),
      (3 : ℝ) ^ (-(κ₀ * ((n : ℝ) - k))) * (w k + (δ k - δ n)) ≤
        G * (K * s ^ 2 + (K + 1 + M) * y ^ 2) := by
    refine (Finset.sum_le_sum htop).trans ?_
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ hTnn
    refine (sum_Ico_pow_sub_le hρ0.le hρ1 (ℓ + j) (n + 1) n le_rfl).trans ?_
    rw [Nat.sub_self, pow_zero, hG]
  have hSrest : ∑ k ∈ Finset.Ico r₀ (ℓ + j),
      (3 : ℝ) ^ (-(κ₀ * ((n : ℝ) - k))) * (w k + (δ k - δ n)) ≤ G * (V + M) * s ^ 2 := by
    refine (Finset.sum_le_sum hrest).trans ?_
    rw [← Finset.sum_mul]
    have h1 := sum_Ico_pow_sub_le hρ0.le hρ1 r₀ (ℓ + j) n (by omega)
    have h2 : ρ ^ (n + 1 - (ℓ + j)) ≤ ρ ^ j :=
      pow_le_pow_of_le_one hρ0.le hρ1.le (by omega)
    have h3 : ρ ^ (n + 1 - (ℓ + j)) / (1 - ρ) ≤ G * s ^ 2 := by
      rw [hs2, hG]
      calc ρ ^ (n + 1 - (ℓ + j)) / (1 - ρ) ≤ ρ ^ j / (1 - ρ) :=
            div_le_div_of_nonneg_right h2 h1ρ.le
        _ = 1 / (1 - ρ) * ρ ^ j := by ring
    calc _ ≤ ρ ^ (n + 1 - (ℓ + j)) / (1 - ρ) * (V + M) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ G * s ^ 2 * (V + M) := mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = G * (V + M) * s ^ 2 := by ring
  have hL : (3 : ℝ) ^ (-(κ₀ * ((n : ℝ) - r₀))) ≤ s ^ 2 := by
    rw [hs2, hρ, ← three_rpow_neg_mul_natCast]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have : ((r₀ + j : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : r₀ + j ≤ n)
    push_cast at this
    have h := mul_le_mul_of_nonneg_left (show (j : ℝ) ≤ n - r₀ by linarith) hκ₀.le
    linarith
  have hsq : δ n ^ 2 ≤ P * s ^ 2 + Q * y ^ 2 := by
    have h1 := hweak n (by omega)
    rw [hsplit] at h1
    calc δ n ^ 2 ≤ C * (G * (V + M) * s ^ 2 + G * (K * s ^ 2 + (K + 1 + M) * y ^ 2) +
          s ^ 2) :=
          h1.trans (mul_le_mul_of_nonneg_left (by linarith) hC)
      _ = P * s ^ 2 + Q * y ^ 2 := by rw [hP, hQ]; ring
  have hK₁ : 0 ≤ 1 + P + Q := by positivity
  have hK₁sq : 1 + P + Q ≤ (1 + P + Q) ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
  have hPK : P ≤ (1 + P + Q) ^ 2 := by linarith
  have hQK : Q ≤ (1 + P + Q) ^ 2 := by linarith
  have hfin : δ n ^ 2 ≤ ((1 + P + Q) * (s + y)) ^ 2 :=
    calc δ n ^ 2 ≤ P * s ^ 2 + Q * y ^ 2 := hsq
      _ ≤ (1 + P + Q) ^ 2 * s ^ 2 + (1 + P + Q) ^ 2 * y ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_right hPK (sq_nonneg s))
            (mul_le_mul_of_nonneg_right hQK (sq_nonneg y))
      _ ≤ (1 + P + Q) ^ 2 * (s + y) ^ 2 := by
          rw [← mul_add]
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          have hsy := mul_nonneg hs0.le hy0
          calc s ^ 2 + y ^ 2 ≤ s ^ 2 + y ^ 2 + 2 * (s * y) := by linarith
            _ = (s + y) ^ 2 := by ring
      _ = ((1 + P + Q) * (s + y)) ^ 2 := by ring
  have := (pow_le_pow_iff_left₀ (hδ0 n) (by positivity) (by norm_num : (2 : ℕ) ≠ 0)).1 hfin
  refine this.trans (le_of_eq ?_)
  rw [hs, hy]
  ring

/-- **From the weak-norm input `(e:weak-input-hc)` to the recursion of `exists_scale_small_gap`**,
on sequences. `v k` are the deviations (`ℝ≥0∞`), bounded by `V` and by the variance bound
`(e:FR-var)` for `ℓ ≥ r ≥ r₀`; the weak input has the start scale `r₀`.
Route (Step 4 of the proof of `p:finite-range`): in
`δ_n² ≤ C(Σ_{k=r₀}^n 3^{-κ₀(n-k)}(v_k + δ_k - δ_n) + 3^{-κ₀(n-r₀)})` split at `k = n - j`: for
`k ≥ n - j` use `(e:FR-var)` with `ℓ = n - 2j` (`k - ℓ ≥ j`, `θ ≥ κ₀`) and
`δ_k - δ_n ≤ x ≤ M^{1/3}x^{2/3}`, `x = δ_{n-2j} - δ_n`; the rest is at most
`(V + M) 3^{-κ₀ j}/(1 - 3^{-κ₀})`, and `3^{-κ₀(n-r₀)} ≤ 3^{-2κ₀ j}`; take square roots. The
constant `K₁` depends on `κ₀, θ, C, K, V, M` only. -/
theorem recursion_of_weak_one {κ₀ θ C K V M : ℝ} (hκ₀ : 0 < κ₀) (hκθ : κ₀ ≤ θ) (hM : 0 < M)
    (hK : 0 ≤ K) (hV : 0 ≤ V) :
    ∃ K₁ : ℝ, 0 < K₁ ∧ ∀ (r₀ r : ℕ), r₀ ≤ r → ∀ (δ : ℕ → ℝ) (v : ℕ → ℝ≥0∞), Antitone δ →
      (∀ n, 0 ≤ δ n) → (∀ n, δ n ≤ M) → (∀ k, v k ≤ ENNReal.ofReal V) →
      (∀ ℓ k : ℕ, r ≤ ℓ → ℓ ≤ k →
        v k ≤ ENNReal.ofReal (K * ((3 : ℝ) ^ (-(θ * ((k : ℝ) - ℓ))) +
          (δ ℓ - δ k) ^ ((2 : ℝ) / 3)))) →
      (∀ n : ℕ, r₀ + 4 ≤ n → ENNReal.ofReal (δ n ^ 2) ≤ ENNReal.ofReal C *
        (∑ k ∈ Finset.Icc r₀ n, ENNReal.ofReal ((3 : ℝ) ^ (-(κ₀ * ((n : ℝ) - k)))) *
            (v k + ENNReal.ofReal (δ k - δ n)) +
          ENNReal.ofReal ((3 : ℝ) ^ (-(κ₀ * ((n : ℝ) - r₀)))))) →
      ∀ j : ℕ, 2 ≤ j → ∀ n : ℕ, r + 2 * j ≤ n →
        δ n ≤ K₁ * ((δ (n - 2 * j) - δ n) ^ ((1 : ℝ) / 3) + (3 : ℝ) ^ (-(κ₀ * j / 2))) := by
  obtain ⟨K₁, hK₁, h⟩ := recursion_of_weak_one_real (κ₀ := κ₀) (θ := θ) (C := max C 0) (K := K)
    (V := V) (M := M) hκ₀ hκθ (le_max_right _ _) hK hV hM
  refine ⟨K₁, hK₁, fun r₀ r hr δ v hanti hδ0 hδM hvV hvar hweak => ?_⟩
  have hfin : ∀ k, v k ≠ ⊤ := fun k => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hvV k)
  refine h r₀ r hr δ (fun k => (v k).toReal) hanti hδ0 hδM (fun k => ENNReal.toReal_nonneg)
    (fun k => ENNReal.toReal_le_of_le_ofReal hV (hvV k)) ?_ ?_
  · intro ℓ k hrℓ hℓk
    refine ENNReal.toReal_le_of_le_ofReal ?_ (hvar ℓ k hrℓ hℓk)
    exact mul_nonneg hK (add_nonneg (Real.rpow_nonneg (by norm_num) _)
      (Real.rpow_nonneg (sub_nonneg.2 (hanti hℓk)) _))
  · intro n hn
    have h1 := hweak n hn
    have hnn : ∀ k ∈ Finset.Icc r₀ n, 0 ≤ (3 : ℝ) ^ (-(κ₀ * ((n : ℝ) - k))) *
        ((v k).toReal + (δ k - δ n)) := by
      intro k hk
      exact mul_nonneg (Real.rpow_nonneg (by norm_num) _)
        (add_nonneg ENNReal.toReal_nonneg (sub_nonneg.2 (hanti (Finset.mem_Icc.1 hk).2)))
    have hterm : ∀ k ∈ Finset.Icc r₀ n,
        ENNReal.ofReal ((3 : ℝ) ^ (-(κ₀ * ((n : ℝ) - k)))) * (v k + ENNReal.ofReal (δ k - δ n)) =
          ENNReal.ofReal ((3 : ℝ) ^ (-(κ₀ * ((n : ℝ) - k))) *
            ((v k).toReal + (δ k - δ n))) := by
      intro k hk
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _),
        ENNReal.ofReal_add ENNReal.toReal_nonneg (sub_nonneg.2 (hanti (Finset.mem_Icc.1 hk).2)),
        ENNReal.ofReal_toReal (hfin k)]
    have hC : ENNReal.ofReal C = ENNReal.ofReal (max C 0) := by
      rcases le_total C 0 with hC0 | hC0
      · rw [max_eq_right hC0, ENNReal.ofReal_of_nonpos hC0, ENNReal.ofReal_zero]
      · rw [max_eq_left hC0]
    have hsum : 0 ≤ ∑ k ∈ Finset.Icc r₀ n, (3 : ℝ) ^ (-(κ₀ * ((n : ℝ) - k))) *
        ((v k).toReal + (δ k - δ n)) := Finset.sum_nonneg hnn
    have hL : 0 ≤ (3 : ℝ) ^ (-(κ₀ * ((n : ℝ) - r₀))) := Real.rpow_nonneg (by norm_num) _
    rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg hnn,
      ← ENNReal.ofReal_add hsum hL, hC, ← ENNReal.ofReal_mul (le_max_right _ _),
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg (le_max_right _ _) (add_nonneg hsum hL))] at h1
    exact h1

end LatticeHC

end
