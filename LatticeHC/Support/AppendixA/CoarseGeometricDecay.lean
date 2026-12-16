import LatticeHC.Support.AppendixA.CoarseDefs

/-!
# Geometric decay from the contraction recursion

A sequence satisfying the contraction recursion of Step 5 of the proof of `p:finite-range` decays
geometrically.
-/

universe u

open MeasureTheory ProbabilityTheory Filter Topology LatticeProb Matrix
open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- Splitting off the last term of the convolution `∑_{i ≤ j} a^{j-i} r^i`. -/
private lemma sum_range_succ_pow_mul (a r : ℝ) (j : ℕ) :
    ∑ i ∈ Finset.range (j + 1), a ^ (j + 1 - i) * r ^ i =
      a * ∑ i ∈ Finset.range j, a ^ (j - i) * r ^ i + a * r ^ j := by
  rw [Finset.sum_range_succ, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl (fun i hi => ?_)
    have hij : i ≤ j := (Finset.mem_range.1 hi).le
    rw [show j + 1 - i = (j - i) + 1 by omega, pow_succ]
    ring
  · simp

/-- Closed form of the truncated convolution: `(r - a) ∑_{i<j} a^{j-i} r^i = a (r^j - a^j)`. -/
private lemma sub_mul_sum_pow_mul (a r : ℝ) (j : ℕ) :
    (r - a) * ∑ i ∈ Finset.range j, a ^ (j - i) * r ^ i = a * (r ^ j - a ^ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ_pow_mul]
    linear_combination a * ih

/-- Pure-real core of the induction step: the weighted sum of the previous terms, after the
`-δ_j` has been moved to the left, is at most `λ (1 + C₂ A_j) ϱ^j` with `λ = 1 - μ`. -/
private lemma weighted_sum_le {a ϱ C₂ μ r u Q A : ℝ} (ha : 0 ≤ a) (haϱ : a < ϱ) (hϱ : ϱ < 1)
    (hC₂ : 0 < C₂) (hμ : 0 < μ) (hμX : μ * (1 + C₂ * a / (1 - a)) ≤ 1 / 2)
    (hR2 : C₂ * (a * (1 - ϱ)) ≤ 1 / 2 * ((ϱ - a) * (1 - a))) (hr : r ≤ 1) (hu : 0 ≤ u)
    (hur : u ≤ r) (hQ : (ϱ - a) * Q = a * (r - u)) (hA : (1 - a) * A = a * (1 - u)) :
    C₂ * Q ≤ (1 - μ) * (1 + C₂ * A) * r := by
  have hp : 0 < ϱ - a := sub_pos.2 haϱ
  have hq : 0 < 1 - a := by linarith
  have hr0 : 0 ≤ r := hu.trans hur
  have h1 : (ϱ - a) * (1 - a) * Q = (1 - a) * a * (r - u) := by
    calc (ϱ - a) * (1 - a) * Q = (1 - a) * ((ϱ - a) * Q) := by ring
      _ = (1 - a) * a * (r - u) := by rw [hQ]; ring
  have h2 : (ϱ - a) * (1 - a) * A = (ϱ - a) * a * (1 - u) := by
    calc (ϱ - a) * (1 - a) * A = (ϱ - a) * ((1 - a) * A) := by ring
      _ = (ϱ - a) * a * (1 - u) := by rw [hA]; ring
  have h3 : (1 - a) * a * (r - u) ≤ r * ((ϱ - a) * a * (1 - u)) + r * a * (1 - ϱ) := by
    nlinarith [mul_nonneg (mul_nonneg ha hu) (sub_nonneg.2 hϱ.le),
      mul_nonneg (mul_nonneg (mul_nonneg ha hu) hp.le) (sub_nonneg.2 hr)]
  have h4 : ((ϱ - a) * (1 - a)) * (C₂ * Q) ≤ ((ϱ - a) * (1 - a)) * (r * (C₂ * A + 1 / 2)) := by
    calc ((ϱ - a) * (1 - a)) * (C₂ * Q) = C₂ * ((ϱ - a) * (1 - a) * Q) := by ring
      _ = C₂ * ((1 - a) * a * (r - u)) := by rw [h1]
      _ ≤ C₂ * (r * ((ϱ - a) * a * (1 - u)) + r * a * (1 - ϱ)) :=
          mul_le_mul_of_nonneg_left h3 hC₂.le
      _ = r * (C₂ * ((ϱ - a) * a * (1 - u))) + r * (C₂ * (a * (1 - ϱ))) := by ring
      _ ≤ r * (C₂ * ((ϱ - a) * a * (1 - u))) + r * (1 / 2 * ((ϱ - a) * (1 - a))) := by
          gcongr
      _ = ((ϱ - a) * (1 - a)) * (r * (C₂ * A + 1 / 2)) := by rw [← h2]; ring
  have h5 : C₂ * Q ≤ r * (C₂ * A + 1 / 2) := le_of_mul_le_mul_left h4 (mul_pos hp hq)
  have hAle : A ≤ a / (1 - a) := by
    rw [le_div_iff₀ hq, mul_comm, hA]
    nlinarith
  have hy : C₂ * A ≤ C₂ * a / (1 - a) := by
    calc C₂ * A ≤ C₂ * (a / (1 - a)) := mul_le_mul_of_nonneg_left hAle hC₂.le
      _ = C₂ * a / (1 - a) := by ring
  have hAnn : 0 ≤ A := by
    have : 0 ≤ (1 - a) * A := by rw [hA]; exact mul_nonneg ha (by linarith)
    exact nonneg_of_mul_nonneg_right (by linarith) hq
  have h6 : μ * (1 + C₂ * A) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (by linarith) hμ.le).trans hμX
  have h7 : C₂ * A + 1 / 2 ≤ (1 - μ) * (1 + C₂ * A) := by nlinarith
  calc C₂ * Q ≤ r * (C₂ * A + 1 / 2) := h5
    _ ≤ r * ((1 - μ) * (1 + C₂ * A)) := mul_le_mul_of_nonneg_left h7 hr0
    _ = (1 - μ) * (1 + C₂ * A) * r := by ring

/-- Interpolation between a smallness bound and a geometric bound: if `0 ≤ x ≤ ε ≤ 1`,
`x ≤ C ϱ^m`, `3 i ≤ 4 m` and `ε C ≤ s³`, then `x² ≤ s C ϱ^i`. -/
private lemma sq_le_of_interpolation {x ε C s ϱ : ℝ} {m i : ℕ} (hx : 0 ≤ x) (hxε : x ≤ ε)
    (hε : ε ≤ 1) (hs : 0 ≤ s) (hC : 0 < C) (hϱ0 : 0 ≤ ϱ) (hϱ1 : ϱ ≤ 1)
    (hxm : x ≤ C * ϱ ^ m) (him : 3 * i ≤ 4 * m) (hεC : ε * C ≤ s ^ 3) :
    x ^ 2 ≤ s * C * ϱ ^ i := by
  have hε0 : 0 ≤ ε := hx.trans hxε
  have h4 : x ^ 4 ≤ C ^ 4 * ϱ ^ (3 * i) := by
    calc x ^ 4 ≤ (C * ϱ ^ m) ^ 4 := pow_le_pow_left₀ hx hxm 4
      _ = C ^ 4 * ϱ ^ (m * 4) := by rw [mul_pow, ← pow_mul]
      _ ≤ C ^ 4 * ϱ ^ (3 * i) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hϱ0 hϱ1 (by omega)) (by positivity)
  have h2 : x ^ 2 ≤ ε := by
    have : x ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ hx hxε 2
    nlinarith
  have h7 : (x ^ 2) ^ 3 ≤ (s * C * ϱ ^ i) ^ 3 := by
    calc (x ^ 2) ^ 3 = x ^ 2 * x ^ 4 := by ring
      _ ≤ ε * (C ^ 4 * ϱ ^ (3 * i)) :=
          mul_le_mul h2 h4 (by positivity) hε0
      _ = (ε * C) * C ^ 3 * ϱ ^ (3 * i) := by ring
      _ ≤ s ^ 3 * C ^ 3 * ϱ ^ (3 * i) := by gcongr
      _ = (s * C * ϱ ^ i) ^ 3 := by rw [mul_pow, mul_pow, ← pow_mul, mul_comm i 3]
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h7

/-- The decay rate: some `ϱ < 1` above both `a` and `c`, close enough to `1` that the geometric
sums with ratios `a / ϱ` and `a` are comparable. -/
private lemma exists_decay_rate {a c C₂ : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hc1 : c < 1)
    (hC₂ : 1 ≤ C₂) :
    ∃ ϱ : ℝ, a < ϱ ∧ c < ϱ ∧ ϱ < 1 ∧
      C₂ * (a * (1 - ϱ)) ≤ 1 / 2 * ((ϱ - a) * (1 - a)) := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 1 - max a c := ⟨_, rfl⟩
  have hmax : max a c < 1 := max_lt ha1 hc1
  have ht0 : 0 < t := by rw [ht]; linarith
  have ht1 : t ≤ 1 := by rw [ht]; linarith [le_max_left a c]
  have hat : a ≤ 1 - t := by rw [ht]; linarith [le_max_left a c]
  have hct : c ≤ 1 - t := by rw [ht]; linarith [le_max_right a c]
  have hC₂0 : 0 < C₂ := by linarith
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = t ^ 2 / (8 * C₂) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hCε : C₂ * ε = t ^ 2 / 8 := by rw [hε]; field_simp
  have hεt : ε ≤ t / 8 := by
    rw [hε, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  refine ⟨1 - ε, by linarith, by linarith, by linarith, ?_⟩
  have h1 : C₂ * (a * (1 - (1 - ε))) = a * (t ^ 2 / 8) := by rw [← hCε]; ring
  have h2 : a * (t ^ 2 / 8) ≤ t ^ 2 / 8 := mul_le_of_le_one_left (by positivity) (by linarith)
  have hp : 7 * t / 8 ≤ 1 - ε - a := by linarith
  have hq : t ≤ 1 - a := by linarith
  have h3 : 7 * t / 8 * t ≤ (1 - ε - a) * (1 - a) :=
    mul_le_mul hp hq ht0.le (by linarith)
  nlinarith [sq_nonneg t]

/-- Constants closing the induction: `C` and `s` positive with
`C₂ K (s C + E) F + C₂ ≤ μ C`. -/
private lemma exists_closing_constants {μ C₂ K E F : ℝ} (hμ : 0 < μ) (hC₂ : 0 < C₂)
    (hK : 0 ≤ K) (hE : 0 ≤ E) (hF : 0 ≤ F) :
    ∃ C s : ℝ, 0 < C ∧ 0 < s ∧ C₂ * K * (s * C + E) * F + C₂ ≤ μ * C := by
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = 2 * (C₂ * K * E * F + C₂) / μ := ⟨_, rfl⟩
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = μ / (2 * (C₂ * K * F + 1)) := ⟨_, rfl⟩
  have hC0 : 0 < C := by rw [hCdef]; positivity
  have hs0 : 0 < s := by rw [hsdef]; positivity
  have hC : μ * C = 2 * (C₂ * K * E * F + C₂) := by rw [hCdef]; field_simp
  have hs : s * (C₂ * K * F + 1) = μ / 2 := by rw [hsdef]; field_simp
  have hKF : 0 ≤ C₂ * K * F := by positivity
  have hsle : C₂ * K * F * s ≤ μ / 2 := by nlinarith
  refine ⟨C, s, hC0, hs0, ?_⟩
  calc C₂ * K * (s * C + E) * F + C₂ = (C₂ * K * F * s) * C + (C₂ * K * E * F + C₂) := by ring
    _ ≤ (μ / 2) * C + (C₂ * K * E * F + C₂) := by gcongr
    _ ≤ μ * C := by linarith

/-- Index bookkeeping for the three-quarter scale: if `i ≤ j` and `4 ≤ j` then
`⌈3 i / 4⌉ < j` and `3 i ≤ 4 ⌈3 i / 4⌉`. -/
private lemma ceil_three_quarters {i j : ℕ} (hij : i ≤ j) (hj : 4 ≤ j) :
    ⌈(3 * (i : ℝ)) / 4⌉₊ < j ∧ 3 * i ≤ 4 * ⌈(3 * (i : ℝ)) / 4⌉₊ := by
  have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
  have hj' : (4 : ℝ) ≤ j := by exact_mod_cast hj
  constructor
  · have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 3 * (i : ℝ) / 4 by positivity)
    have h2 : (⌈(3 * (i : ℝ)) / 4⌉₊ : ℝ) < j := by linarith
    exact_mod_cast h2
  · have h1 := Nat.le_ceil ((3 * (i : ℝ)) / 4)
    have h2 : (3 * i : ℝ) ≤ 4 * ⌈(3 * (i : ℝ)) / 4⌉₊ := by linarith
    exact_mod_cast h2

/-- Geometric decay from the recursion, for an abstract weight family `w`, `w₀` equal to powers
of `a` and an abstract remainder `e` bounded by `E ϱ^i`. -/
private lemma geometric_decay_of_weighted_recursion {a ϱ E C₂ K : ℝ} (ha0 : 0 < a)
    (haϱ : a < ϱ) (hϱ1 : ϱ < 1) (hC₂ : 1 ≤ C₂) (hK : 0 ≤ K) (hE : 0 ≤ E)
    (hR2 : C₂ * (a * (1 - ϱ)) ≤ 1 / 2 * ((ϱ - a) * (1 - a)))
    (w : ℕ → ℕ → ℝ) (w₀ e : ℕ → ℝ)
    (hw : ∀ j i : ℕ, i ≤ j → w j i = a ^ (j - i)) (hw₀ : ∀ j, w₀ j = a ^ j)
    (he : ∀ i, 0 ≤ e i ∧ e i ≤ E * ϱ ^ i) :
    ∃ ε₁ C₁ : ℝ, 0 < ε₁ ∧ 0 < C₁ ∧ ∀ δ : ℕ → ℝ, Antitone δ → (∀ j, 0 ≤ δ j) → δ 0 ≤ ε₁ →
      (∀ j : ℕ, 4 ≤ j → δ j ≤ C₂ * (∑ i ∈ Finset.range (j + 1), w j i *
        (K * (δ ⌈(3 * (i : ℝ)) / 4⌉₊ ^ 2 + e i) + (δ i - δ j)) + w₀ j)) →
      ∀ j : ℕ, δ j ≤ C₁ * ϱ ^ j := by
  have hC₂0 : 0 < C₂ := by linarith
  have hϱ0 : 0 < ϱ := ha0.trans haϱ
  have hp : 0 < ϱ - a := sub_pos.2 haϱ
  have hq : 0 < 1 - a := by linarith
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = C₂ * a / (1 - a) := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = 1 / (2 * (1 + X)) := ⟨_, rfl⟩
  have hμ0 : 0 < μ := by rw [hμ]; positivity
  have hμX : μ * (1 + C₂ * a / (1 - a)) ≤ 1 / 2 := by
    rw [← hX, hμ]
    exact (by field_simp : 1 / (2 * (1 + X)) * (1 + X) = 1 / 2).le
  obtain ⟨F, hF⟩ : ∃ F : ℝ, F = ϱ / (ϱ - a) := ⟨_, rfl⟩
  have hF0 : 0 ≤ F := by rw [hF]; positivity
  have hFeq : (ϱ - a) * F = ϱ := by rw [hF]; field_simp
  obtain ⟨C₁, s, hC₁, hs, hCs⟩ := exists_closing_constants hμ0 hC₂0 hK hE hF0
  obtain ⟨ε₁, hε₁⟩ : ∃ ε₁ : ℝ, ε₁ = min 1 (min (C₁ * ϱ ^ 3) (s ^ 3 / C₁)) := ⟨_, rfl⟩
  have hε₁0 : 0 < ε₁ := by rw [hε₁]; positivity
  have hε₁1 : ε₁ ≤ 1 := by rw [hε₁]; exact min_le_left _ _
  have hε₁2 : ε₁ ≤ C₁ * ϱ ^ 3 := by rw [hε₁]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hε₁3 : ε₁ * C₁ ≤ s ^ 3 := by
    have h : ε₁ ≤ s ^ 3 / C₁ := by rw [hε₁]; exact (min_le_right _ _).trans (min_le_right _ _)
    rwa [le_div_iff₀ hC₁] at h
  refine ⟨ε₁, C₁, hε₁0, hC₁, fun δ hδ hδ0 hδε hrec j => ?_⟩
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  by_cases hj : j < 4
  · calc δ j ≤ δ 0 := hδ (Nat.zero_le j)
      _ ≤ ε₁ := hδε
      _ ≤ C₁ * ϱ ^ 3 := hε₁2
      _ ≤ C₁ * ϱ ^ j :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hϱ0.le hϱ1.le (by omega)) hC₁.le
  · have hj4 : 4 ≤ j := by omega
    have hsq : ∀ i, i ≤ j → δ ⌈(3 * (i : ℝ)) / 4⌉₊ ^ 2 ≤ s * C₁ * ϱ ^ i := by
      intro i hij
      obtain ⟨hlt, h34⟩ := ceil_three_quarters hij hj4
      exact sq_le_of_interpolation (hδ0 _) ((hδ (Nat.zero_le _)).trans hδε) hε₁1 hs.le hC₁
        hϱ0.le hϱ1.le (ih _ hlt) h34 hε₁3
    have hterm : ∀ i, i ≤ j → w j i * (K * (δ ⌈(3 * (i : ℝ)) / 4⌉₊ ^ 2 + e i)) ≤
        (K * (s * C₁ + E)) * (a ^ (j - i) * ϱ ^ i) := by
      intro i hij
      rw [hw j i hij]
      have h1 : K * (δ ⌈(3 * (i : ℝ)) / 4⌉₊ ^ 2 + e i) ≤ K * ((s * C₁ + E) * ϱ ^ i) :=
        mul_le_mul_of_nonneg_left (by linarith [hsq i hij, (he i).2]) hK
      calc a ^ (j - i) * (K * (δ ⌈(3 * (i : ℝ)) / 4⌉₊ ^ 2 + e i))
          ≤ a ^ (j - i) * (K * ((s * C₁ + E) * ϱ ^ i)) :=
            mul_le_mul_of_nonneg_left h1 (pow_nonneg ha0.le _)
        _ = (K * (s * C₁ + E)) * (a ^ (j - i) * ϱ ^ i) := by ring
    obtain ⟨Q, hQdef⟩ : ∃ Q : ℝ, Q = ∑ i ∈ Finset.range j, a ^ (j - i) * ϱ ^ i := ⟨_, rfl⟩
    obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = ∑ i ∈ Finset.range j, a ^ (j - i) := ⟨_, rfl⟩
    have hQ : (ϱ - a) * Q = a * (ϱ ^ j - a ^ j) := by
      rw [hQdef]; exact sub_mul_sum_pow_mul a ϱ j
    have hA : (1 - a) * A = a * (1 - a ^ j) := by
      have h := sub_mul_sum_pow_mul a 1 j
      simp only [one_pow, mul_one] at h
      rw [hAdef]; exact h
    have hAnn : 0 ≤ A := by
      rw [hAdef]; exact Finset.sum_nonneg (fun i _ => pow_nonneg ha0.le _)
    have hG : ∑ i ∈ Finset.range (j + 1), a ^ (j - i) * ϱ ^ i ≤ F * ϱ ^ j := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, ← hQdef]
      refine le_of_mul_le_mul_left ?_ hp
      calc (ϱ - a) * (Q + ϱ ^ j) = a * (ϱ ^ j - a ^ j) + (ϱ - a) * ϱ ^ j := by rw [mul_add, hQ]
        _ ≤ ϱ * ϱ ^ j := by nlinarith [mul_nonneg ha0.le (pow_nonneg ha0.le j)]
        _ = (ϱ - a) * (F * ϱ ^ j) := by rw [← mul_assoc, hFeq]
    have hS₁ : ∑ i ∈ Finset.range (j + 1), w j i * (K * (δ ⌈(3 * (i : ℝ)) / 4⌉₊ ^ 2 + e i)) ≤
        K * (s * C₁ + E) * (F * ϱ ^ j) := by
      calc ∑ i ∈ Finset.range (j + 1), w j i * (K * (δ ⌈(3 * (i : ℝ)) / 4⌉₊ ^ 2 + e i))
          ≤ ∑ i ∈ Finset.range (j + 1), (K * (s * C₁ + E)) * (a ^ (j - i) * ϱ ^ i) :=
            Finset.sum_le_sum (fun i hi => hterm i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))
        _ = K * (s * C₁ + E) * ∑ i ∈ Finset.range (j + 1), a ^ (j - i) * ϱ ^ i := by
            rw [← Finset.mul_sum]
        _ ≤ K * (s * C₁ + E) * (F * ϱ ^ j) :=
            mul_le_mul_of_nonneg_left hG (by positivity)
    have hS₂ : ∑ i ∈ Finset.range (j + 1), w j i * (δ i - δ j) ≤ C₁ * Q - δ j * A := by
      rw [Finset.sum_range_succ, sub_self, mul_zero, add_zero]
      calc ∑ i ∈ Finset.range j, w j i * (δ i - δ j)
          ≤ ∑ i ∈ Finset.range j, a ^ (j - i) * (C₁ * ϱ ^ i - δ j) := by
            refine Finset.sum_le_sum (fun i hi => ?_)
            have hij : i < j := Finset.mem_range.1 hi
            rw [hw j i hij.le]
            exact mul_le_mul_of_nonneg_left (by linarith [ih i hij]) (pow_nonneg ha0.le _)
        _ = C₁ * Q - δ j * A := by
            rw [hQdef, hAdef, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl (fun i _ => by ring)
    have hWS : C₂ * Q ≤ (1 - μ) * (1 + C₂ * A) * ϱ ^ j :=
      weighted_sum_le ha0.le haϱ hϱ1 hC₂0 hμ0 hμX hR2 (pow_le_one₀ hϱ0.le hϱ1.le)
        (pow_nonneg ha0.le j) (pow_le_pow_left₀ ha0.le haϱ.le j) hQ hA
    have hsplit : ∑ i ∈ Finset.range (j + 1), w j i *
        (K * (δ ⌈(3 * (i : ℝ)) / 4⌉₊ ^ 2 + e i) + (δ i - δ j)) =
        ∑ i ∈ Finset.range (j + 1), w j i * (K * (δ ⌈(3 * (i : ℝ)) / 4⌉₊ ^ 2 + e i)) +
        ∑ i ∈ Finset.range (j + 1), w j i * (δ i - δ j) := by
      simp only [mul_add, Finset.sum_add_distrib]
    have hmain : δ j ≤ C₂ * (K * (s * C₁ + E) * (F * ϱ ^ j) + (C₁ * Q - δ j * A) + ϱ ^ j) := by
      refine (hrec j hj4).trans (mul_le_mul_of_nonneg_left ?_ hC₂0.le)
      rw [hsplit, hw₀ j]
      linarith [pow_le_pow_left₀ ha0.le haϱ.le j]
    have hP : 0 ≤ ϱ ^ j := pow_nonneg hϱ0.le j
    have h8 : (C₂ * K * (s * C₁ + E) * F + C₂) * ϱ ^ j ≤ μ * C₁ * ϱ ^ j :=
      mul_le_mul_of_nonneg_right hCs hP
    have h9 : C₁ * (C₂ * Q) ≤ C₁ * ((1 - μ) * (1 + C₂ * A) * ϱ ^ j) :=
      mul_le_mul_of_nonneg_left hWS hC₁.le
    have h10 : 0 ≤ μ * C₁ * ϱ ^ j * (C₂ * A) :=
      mul_nonneg (mul_nonneg (mul_nonneg hμ0.le hC₁.le) hP) (mul_nonneg hC₂0.le hAnn)
    have h11 : δ j * (1 + C₂ * A) ≤ (C₁ * ϱ ^ j) * (1 + C₂ * A) := by
      nlinarith [hmain, h8, h9, h10]
    exact le_of_mul_le_mul_right h11 (by have := mul_nonneg hC₂0.le hAnn; linarith)

/-- **Step 5: geometric decay from the recursion.** The exponent `ϱ` depends on `κ₀, C₂, θ`
only; the smallness `ε₁` and the constant `C₁` also on `K` (hence on `M`). The hypothesis is the
display obtained by inserting `(e:FR-fluct)` into `(e:weak-input)`, with
`δ j = δ'_{n₁+j}`. Route (Step 5 of the proof of `p:finite-range`): move `-δ_j` to the left to get
the factor `1 + C₂T_j`; choose `ϱ ∈ (max{3^{-κ₀}, 3^{-η}, 1/3}, 1)`, `η = min{κ₀, θ/4}/2`, and
`λ < 1` with `C₂Σ_{h≤j}3^{-κ₀h}ϱ^{-h} ≤ λ(1 + C₂T_j)`; with `C₁ = 2C₂K'/(1-λ)` and `ε₁` small, prove
`δ_j ≤ C₁ϱ^j` by strong induction, using `δ² ≤ min{ε₁², C₁²ϱ^{3i/2}} ≤ ε₁^{2/3}C₁^{4/3}ϱ^i` and
the base cases `j ≤ 3` from `δ_j ≤ δ_0 ≤ ε₁ ≤ C₁ϱ³`. -/
theorem geometric_decay_of_recursion (κ₀ C₂ θ : ℝ) (hκ₀ : 0 < κ₀) (hC₂ : 1 ≤ C₂) (hθ : 0 < θ) :
    ∃ ϱ : ℝ, 0 < ϱ ∧ ϱ < 1 ∧ ∀ K : ℝ, 0 ≤ K → ∃ ε₁ C₁ : ℝ, 0 < ε₁ ∧ 0 < C₁ ∧
      ∀ δ : ℕ → ℝ, Antitone δ → (∀ j, 0 ≤ δ j) → δ 0 ≤ ε₁ →
      (∀ j : ℕ, 4 ≤ j → δ j ≤ C₂ * (∑ i ∈ Finset.range (j + 1),
          (3 : ℝ) ^ (-(κ₀ * ((j : ℝ) - i))) *
            (K * (δ ⌈(3 * (i : ℝ)) / 4⌉₊ ^ 2 +
              (3 : ℝ) ^ (-(θ * ((i : ℝ) - ⌈(3 * (i : ℝ)) / 4⌉₊)))) + (δ i - δ j)) +
          (3 : ℝ) ^ (-(κ₀ * j)))) →
      ∀ j : ℕ, δ j ≤ C₁ * ϱ ^ j := by
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (3 : ℝ) ^ (-κ₀) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (3 : ℝ) ^ (-(θ / 4)) := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; exact Real.rpow_pos_of_pos (by norm_num) _
  have ha1 : a < 1 := by
    rw [ha]; exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hc0 : 0 < c := by rw [hc]; exact Real.rpow_pos_of_pos (by norm_num) _
  have hc1 : c < 1 := by
    rw [hc]; exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  obtain ⟨ϱ, haϱ, hcϱ, hϱ1, hR2⟩ := exists_decay_rate ha0.le ha1 hc1 hC₂
  refine ⟨ϱ, ha0.trans haϱ, hϱ1, fun K hK => ?_⟩
  have hw : ∀ j i : ℕ, i ≤ j →
      (3 : ℝ) ^ (-(κ₀ * ((j : ℝ) - i))) = a ^ (j - i) := by
    intro j i hij
    have h : -(κ₀ * ((j : ℝ) - i)) = (-κ₀) * ((j - i : ℕ) : ℝ) := by
      rw [Nat.cast_sub hij]; ring
    rw [h, Real.rpow_mul_natCast (by norm_num), ha]
  have hw₀ : ∀ j : ℕ, (3 : ℝ) ^ (-(κ₀ * (j : ℝ))) = a ^ j := by
    intro j
    have h : -(κ₀ * (j : ℝ)) = (-κ₀) * (j : ℝ) := by ring
    rw [h, Real.rpow_mul_natCast (by norm_num), ha]
  have he : ∀ i : ℕ, 0 ≤ (3 : ℝ) ^ (-(θ * ((i : ℝ) - ⌈(3 * (i : ℝ)) / 4⌉₊))) ∧
      (3 : ℝ) ^ (-(θ * ((i : ℝ) - ⌈(3 * (i : ℝ)) / 4⌉₊))) ≤ (3 : ℝ) ^ θ * ϱ ^ i := by
    intro i
    refine ⟨Real.rpow_nonneg (by norm_num) _, ?_⟩
    have hm := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 3 * (i : ℝ) / 4 by positivity)
    have hexp : -(θ * ((i : ℝ) - ⌈(3 * (i : ℝ)) / 4⌉₊)) ≤ θ + (-(θ / 4)) * (i : ℝ) := by
      have h : (i : ℝ) / 4 - 1 ≤ (i : ℝ) - ⌈(3 * (i : ℝ)) / 4⌉₊ := by linarith
      nlinarith [mul_le_mul_of_nonneg_left h hθ.le]
    calc (3 : ℝ) ^ (-(θ * ((i : ℝ) - ⌈(3 * (i : ℝ)) / 4⌉₊)))
        ≤ (3 : ℝ) ^ (θ + (-(θ / 4)) * (i : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = (3 : ℝ) ^ θ * c ^ i := by
          rw [Real.rpow_add (by norm_num), Real.rpow_mul_natCast (by norm_num), hc]
      _ ≤ (3 : ℝ) ^ θ * ϱ ^ i :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc0.le hcϱ.le i)
            (Real.rpow_nonneg (by norm_num) _)
  obtain ⟨ε₁, C₁, hε₁, hC₁, H⟩ := geometric_decay_of_weighted_recursion
    (E := (3 : ℝ) ^ θ) ha0 haϱ hϱ1 hC₂ hK (Real.rpow_nonneg (by norm_num) _) hR2
    (fun j i => (3 : ℝ) ^ (-(κ₀ * ((j : ℝ) - i)))) (fun j => (3 : ℝ) ^ (-(κ₀ * (j : ℝ))))
    (fun i => (3 : ℝ) ^ (-(θ * ((i : ℝ) - ⌈(3 * (i : ℝ)) / 4⌉₊)))) hw hw₀ he
  exact ⟨ε₁, C₁, hε₁, hC₁, H⟩

end LatticeHC

end
