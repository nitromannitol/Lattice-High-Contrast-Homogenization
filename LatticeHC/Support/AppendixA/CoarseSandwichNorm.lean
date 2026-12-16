import LatticeHC.Support.AppendixA.CoarseDefs

/-!
# Operator norms from the sandwich, and the second recursion

Two symmetric matrices `A`, `B` dual to each other and bounded by scalar sandwiches are close to
scalar matrices in operator norm; and the arithmetic of the contraction recursion of Step 5 of the
proof of `p:finite-range`.
-/

universe u

open MeasureTheory ProbabilityTheory Filter Topology LatticeProb Matrix
open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- The quadratic form of `X - a • 1` is the form of `X` minus `a |p|²`. -/
private lemma dotProduct_sub_smul_one_mulVec (X : Matrix (Fin d) (Fin d) ℝ) (a : ℝ)
    (p : Fin d → ℝ) :
    p ⬝ᵥ ((X - a • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ p) = p ⬝ᵥ (X *ᵥ p) - a * (p ⬝ᵥ p) := by
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
    smul_eq_mul]

/-- The squared Euclidean length `p ⬝ᵥ p` is nonnegative. -/
private lemma dotProduct_self_nonneg_real (p : Fin d → ℝ) : 0 ≤ p ⬝ᵥ p :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (p i)

/-- The form of `X` is at most `(a + ‖X - a • 1‖) |p|²`. -/
private lemma dotProduct_mulVec_le_add_opNorm (X : Matrix (Fin d) (Fin d) ℝ) (a : ℝ)
    (p : Fin d → ℝ) :
    p ⬝ᵥ (X *ᵥ p) ≤ (a + ‖X - a • (1 : Matrix (Fin d) (Fin d) ℝ)‖) * (p ⬝ᵥ p) := by
  have h := (le_abs_self _).trans
    (abs_dotProduct_mulVec_le_opNorm (X - a • (1 : Matrix (Fin d) (Fin d) ℝ)) p)
  rw [dotProduct_sub_smul_one_mulVec] at h
  linarith

/-- A symmetric matrix whose form stays within `C |p|²` of `a |p|²` is within `C` of `a • 1`
in operator norm. -/
private lemma opNorm_sub_smul_one_le_of_forms {X : Matrix (Fin d) (Fin d) ℝ} (hX : X.IsSymm)
    {a C : ℝ} (hC : 0 ≤ C) (hlo : ∀ p : Fin d → ℝ, (a - C) * (p ⬝ᵥ p) ≤ p ⬝ᵥ (X *ᵥ p))
    (hhi : ∀ p : Fin d → ℝ, p ⬝ᵥ (X *ᵥ p) ≤ (a + C) * (p ⬝ᵥ p)) :
    ‖X - a • (1 : Matrix (Fin d) (Fin d) ℝ)‖ ≤ C := by
  refine opNorm_le_of_abs_dotProduct_le (hX.sub (Matrix.isSymm_one.smul a)) hC fun p => ?_
  rw [dotProduct_sub_smul_one_mulVec, abs_le]
  have h1 := hlo p
  have h2 := hhi p
  constructor <;> linarith

/-- From the duality `2 p·q ≤ p·X p + q·Y q` and an upper bound `Y ⪯ s` one gets `X ⪰ s⁻¹`
(test the duality with `q = s⁻¹ p`). -/
private lemma inv_mul_dotProduct_le_of_dual {X Y : Matrix (Fin d) (Fin d) ℝ} {s : ℝ}
    (hs : 0 < s)
    (hdual : ∀ p q : Fin d → ℝ, 2 * (p ⬝ᵥ q) ≤ p ⬝ᵥ (X *ᵥ p) + q ⬝ᵥ (Y *ᵥ q))
    (hY : ∀ q : Fin d → ℝ, q ⬝ᵥ (Y *ᵥ q) ≤ s * (q ⬝ᵥ q)) (p : Fin d → ℝ) :
    s⁻¹ * (p ⬝ᵥ p) ≤ p ⬝ᵥ (X *ᵥ p) := by
  have h1 := hdual p (s⁻¹ • p)
  have h2 := hY (s⁻¹ • p)
  simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul, Matrix.mulVec_smul] at h1 h2
  have h3 : s * (s⁻¹ * (s⁻¹ * (p ⬝ᵥ p))) = s⁻¹ * (p ⬝ᵥ p) := by
    field_simp
  linarith

/-- For `M⁻¹ ≤ b` and `ε ≥ 0`: `b⁻¹ - (b + ε)⁻¹ ≤ M² ε`. -/
private lemma inv_sub_inv_add_le {M b ε : ℝ} (hM : 1 ≤ M) (hb : M⁻¹ ≤ b) (hε : 0 ≤ ε) :
    b⁻¹ - (b + ε)⁻¹ ≤ M ^ 2 * ε := by
  have hM0 : 0 < M := by linarith
  have hb0 : 0 < b := lt_of_lt_of_le (inv_pos.2 hM0) hb
  have hbM : b⁻¹ ≤ M := by rw [inv_le_comm₀ hb0 hM0]; exact hb
  have hbε : 0 < b + ε := by linarith
  have h1 : b⁻¹ - (b + ε)⁻¹ = ε * (b⁻¹ * (b + ε)⁻¹) := by
    have := hb0.ne'
    have := hbε.ne'
    field_simp
    ring
  have h2 : b⁻¹ * (b + ε)⁻¹ ≤ M * M :=
    mul_le_mul hbM ((inv_anti₀ hb0 (by linarith)).trans hbM) (inv_nonneg.2 hbε.le) hM0.le
  rw [h1, sq, mul_comm (M * M) ε]
  exact mul_le_mul_of_nonneg_left h2 hε

/-- **Deterministic matrix sandwich** (`p:finite-range` Step 5). If `A ⪯ S_A`,
`B ⪯ S_B`, `A⁻¹ ⪯ B` (duality, in the form `2 p·q ≤ p·A p + q·B q`), `A, B ≻ 0`, and `a, b ∈
[M⁻¹, M]` with `b⁻¹ ≤ a`, then both `‖A - a‖` and `‖B - b‖` are at most
`2M²(‖S_A - a‖ + ‖S_B - b‖ + (a - b⁻¹))`. Route: for symmetric `U ⪯ X ⪯ W`,
`‖X - a‖ ≤ max(‖U - a‖, ‖W - a‖)` (`opNorm_le_of_abs_dotProduct_le`); `A ⪰ S_B⁻¹` when
`‖S_B - b‖ ≤ b/2` (so `S_B ⪰ b/2` is invertible): test the duality with `q = S_B⁻¹ p`, using
`B ⪯ S_B`; then `‖S_B⁻¹ - b⁻¹‖ ≤ 2M²‖S_B - b‖` and `|b⁻¹ - a| ≤ a - b⁻¹`; if `‖S_B - b‖ > b/2 ≥
1/(2M)` use `0 ⪯ A ⪯ S_A` and `M ≤ 2M²‖S_B - b‖`. For `B` swap the roles, with
`|a⁻¹ - b| = b(a - b⁻¹)/a ≤ M²(a - b⁻¹)`. -/
theorem opNorm_sub_le_of_sandwich {M : ℝ} (hM : 1 ≤ M)
    {A B SA SB : Matrix (Fin d) (Fin d) ℝ} {a b : ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm)
    (hAle : ∀ p : Fin d → ℝ, p ⬝ᵥ (A *ᵥ p) ≤ p ⬝ᵥ (SA *ᵥ p))
    (hBle : ∀ q : Fin d → ℝ, q ⬝ᵥ (B *ᵥ q) ≤ q ⬝ᵥ (SB *ᵥ q))
    (hdual : ∀ p q : Fin d → ℝ, 2 * (p ⬝ᵥ q) ≤ p ⬝ᵥ (A *ᵥ p) + q ⬝ᵥ (B *ᵥ q))
    (ha : M⁻¹ ≤ a ∧ a ≤ M) (hb : M⁻¹ ≤ b ∧ b ≤ M) (hab : b⁻¹ ≤ a) :
    max ‖A - a • (1 : Matrix (Fin d) (Fin d) ℝ)‖ ‖B - b • (1 : Matrix (Fin d) (Fin d) ℝ)‖ ≤
      2 * M ^ 2 * (‖SA - a • (1 : Matrix (Fin d) (Fin d) ℝ)‖ +
        ‖SB - b • (1 : Matrix (Fin d) (Fin d) ℝ)‖ + (a - b⁻¹)) := by
  have hM0 : 0 < M := by linarith
  have hM2 : 1 ≤ M ^ 2 := one_le_pow₀ hM
  have ha0 : 0 < a := lt_of_lt_of_le (inv_pos.2 hM0) ha.1
  have hb0 : 0 < b := lt_of_lt_of_le (inv_pos.2 hM0) hb.1
  have hg : 0 ≤ a - b⁻¹ := by linarith
  have hεA : 0 ≤ ‖SA - a • (1 : Matrix (Fin d) (Fin d) ℝ)‖ := norm_nonneg _
  have hεB : 0 ≤ ‖SB - b • (1 : Matrix (Fin d) (Fin d) ℝ)‖ := norm_nonneg _
  set εA := ‖SA - a • (1 : Matrix (Fin d) (Fin d) ℝ)‖ with hεAdef
  set εB := ‖SB - b • (1 : Matrix (Fin d) (Fin d) ℝ)‖ with hεBdef
  have hT0 : 0 ≤ εA + εB + (a - b⁻¹) := by linarith
  have hMT : εA + εB + (a - b⁻¹) ≤ M ^ 2 * (εA + εB + (a - b⁻¹)) :=
    le_mul_of_one_le_left hT0 hM2
  have hMg : a - b⁻¹ ≤ M ^ 2 * (a - b⁻¹) := le_mul_of_one_le_left hg hM2
  have hMA : 0 ≤ M ^ 2 * εA := mul_nonneg (sq_nonneg M) hεA
  have hMB : 0 ≤ M ^ 2 * εB := mul_nonneg (sq_nonneg M) hεB
  have hC : 0 ≤ 2 * M ^ 2 * (εA + εB + (a - b⁻¹)) := by
    have : 0 ≤ M ^ 2 * (εA + εB + (a - b⁻¹)) := mul_nonneg (sq_nonneg M) hT0
    linarith
  have hAs : ∀ p : Fin d → ℝ, p ⬝ᵥ (A *ᵥ p) ≤ (a + εA) * (p ⬝ᵥ p) := fun p =>
    (hAle p).trans (dotProduct_mulVec_le_add_opNorm SA a p)
  have hBs : ∀ q : Fin d → ℝ, q ⬝ᵥ (B *ᵥ q) ≤ (b + εB) * (q ⬝ᵥ q) := fun q =>
    (hBle q).trans (dotProduct_mulVec_le_add_opNorm SB b q)
  have hAlow := inv_mul_dotProduct_le_of_dual (by linarith : 0 < b + εB) hdual hBs
  have hdual' : ∀ q p : Fin d → ℝ, 2 * (q ⬝ᵥ p) ≤ q ⬝ᵥ (B *ᵥ q) + p ⬝ᵥ (A *ᵥ p) :=
    fun q p => by
      have h := hdual p q
      rw [dotProduct_comm p q] at h
      linarith
  have hBlow := inv_mul_dotProduct_le_of_dual (by linarith : 0 < a + εA) hdual' hAs
  have hAsub := inv_sub_inv_add_le hM hb.1 hεB
  have hBsub := inv_sub_inv_add_le hM ha.1 hεA
  have hba : b - a⁻¹ ≤ M ^ 2 * (a - b⁻¹) := by
    have e : b - a⁻¹ = b * a⁻¹ * (a - b⁻¹) := by
      have := ha0.ne'
      have := hb0.ne'
      field_simp
    have h1 : b * a⁻¹ ≤ M * M := by
      have ha' : a⁻¹ ≤ M := by rw [inv_le_comm₀ ha0 hM0]; exact ha.1
      exact mul_le_mul hb.2 ha' (inv_nonneg.2 ha0.le) hM0.le
    rw [e, sq]
    exact mul_le_mul_of_nonneg_right h1 hg
  refine max_le ?_ ?_
  · refine opNorm_sub_smul_one_le_of_forms hA hC (fun p => ?_) (fun p => ?_)
    · have hle : a - 2 * M ^ 2 * (εA + εB + (a - b⁻¹)) ≤ (b + εB)⁻¹ := by linarith
      exact (mul_le_mul_of_nonneg_right hle (dotProduct_self_nonneg_real p)).trans (hAlow p)
    · refine (hAs p).trans (mul_le_mul_of_nonneg_right ?_ (dotProduct_self_nonneg_real p))
      linarith
  · refine opNorm_sub_smul_one_le_of_forms hB hC (fun q => ?_) (fun q => ?_)
    · have hle : b - 2 * M ^ 2 * (εA + εB + (a - b⁻¹)) ≤ (a + εA)⁻¹ := by linarith
      exact (mul_le_mul_of_nonneg_right hle (dotProduct_self_nonneg_real q)).trans (hBlow q)
    · refine (hBs q).trans (mul_le_mul_of_nonneg_right ?_ (dotProduct_self_nonneg_real q))
      linarith

/-- Converting the `ℝ≥0∞` bound `ofReal δn ≤ ofReal C * (∑ ofReal (w i) * (V i + ofReal (y i)) +
ofReal z)` with `V i ≤ ofReal (x i)` and nonnegative real data into the real bound
`δn ≤ C * (∑ w i * (x i + y i) + z)`. -/
private lemma le_mul_sum_of_ofReal_le {ι : Type*} {s : Finset ι} {C δn z : ℝ} (hC : 0 ≤ C)
    (w x y : ι → ℝ) (V : ι → ℝ≥0∞) (hw : ∀ i ∈ s, 0 ≤ w i) (hx : ∀ i ∈ s, 0 ≤ x i)
    (hy : ∀ i ∈ s, 0 ≤ y i) (hz : 0 ≤ z) (hV : ∀ i ∈ s, V i ≤ ENNReal.ofReal (x i))
    (h : ENNReal.ofReal δn ≤ ENNReal.ofReal C *
      (∑ i ∈ s, ENNReal.ofReal (w i) * (V i + ENNReal.ofReal (y i)) + ENNReal.ofReal z)) :
    δn ≤ C * (∑ i ∈ s, w i * (x i + y i) + z) := by
  have hterm : ∀ i ∈ s, 0 ≤ w i * (x i + y i) := fun i hi =>
    mul_nonneg (hw i hi) (add_nonneg (hx i hi) (hy i hi))
  have hsum : 0 ≤ ∑ i ∈ s, w i * (x i + y i) := Finset.sum_nonneg hterm
  have hR : 0 ≤ C * (∑ i ∈ s, w i * (x i + y i) + z) := mul_nonneg hC (add_nonneg hsum hz)
  refine (ENNReal.ofReal_le_ofReal_iff hR).1 ?_
  refine h.trans ?_
  rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_add hsum hz, ENNReal.ofReal_sum_of_nonneg hterm]
  gcongr with i hi
  calc ENNReal.ofReal (w i) * (V i + ENNReal.ofReal (y i))
      ≤ ENNReal.ofReal (w i) * (ENNReal.ofReal (x i) + ENNReal.ofReal (y i)) := by
        gcongr
        exact hV i hi
    _ = ENNReal.ofReal (w i * (x i + y i)) := by
        rw [ENNReal.ofReal_mul (hw i hi), ENNReal.ofReal_add (hx i hi) (hy i hi)]

/-- **From the weak-norm input `(e:weak-input)` to the recursion of
`geometric_decay_of_recursion`**, on sequences. `δ` is the gap of the normalized conductances,
`v` their deviations, bounded for `n₁ ≤ ℓ ≤ k` by `K(δ_ℓ² + 3^{-θ(k-ℓ)})` (`(e:FR-fluct)`).
Route: re-index `k = n₁ + i`, `n = n₁ + j`, take `ℓ = n₁ + ⌈3i/4⌉`, convert the
`ℝ≥0∞` inequality (all terms are finite) to a real one. -/
theorem recursion_of_weak_two {κ₀ θ C₂ K : ℝ} (hC₂ : 1 ≤ C₂) (hK : 0 ≤ K) (n₁ : ℕ)
    (δ : ℕ → ℝ) (v : ℕ → ℝ≥0∞) (hδ : Antitone δ)
    (hv : ∀ ℓ k : ℕ, n₁ ≤ ℓ → ℓ ≤ k →
      v k ≤ ENNReal.ofReal (K * (δ ℓ ^ 2 + (3 : ℝ) ^ (-(θ * ((k : ℝ) - ℓ))))))
    (hw : ∀ n : ℕ, n₁ + 4 ≤ n → ENNReal.ofReal (δ n) ≤ ENNReal.ofReal C₂ *
      (∑ k ∈ Finset.Icc n₁ n, ENNReal.ofReal ((3 : ℝ) ^ (-(κ₀ * ((n : ℝ) - k)))) *
          (v k + ENNReal.ofReal (δ k - δ n)) +
        ENNReal.ofReal ((3 : ℝ) ^ (-(κ₀ * ((n : ℝ) - n₁)))))) :
    ∀ j : ℕ, 4 ≤ j → δ (n₁ + j) ≤ C₂ * (∑ i ∈ Finset.range (j + 1),
      (3 : ℝ) ^ (-(κ₀ * ((j : ℝ) - i))) *
        (K * (δ (n₁ + ⌈(3 * (i : ℝ)) / 4⌉₊) ^ 2 +
          (3 : ℝ) ^ (-(θ * ((i : ℝ) - ⌈(3 * (i : ℝ)) / 4⌉₊)))) + (δ (n₁ + i) - δ (n₁ + j))) +
      (3 : ℝ) ^ (-(κ₀ * j))) := by
  intro j hj
  have h1 := hw (n₁ + j) (by omega)
  have hIcc : Finset.Icc n₁ (n₁ + j) = Finset.Ico n₁ (n₁ + j + 1) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  have e0 : n₁ + j + 1 - n₁ = j + 1 := by omega
  rw [hIcc, Finset.sum_Ico_eq_sum_range, e0] at h1
  have e1 : ∀ i : ℕ, (((n₁ + j : ℕ) : ℝ) - ((n₁ + i : ℕ) : ℝ)) = (j : ℝ) - i := fun i => by
    push_cast
    ring
  have e2 : (((n₁ + j : ℕ) : ℝ) - (n₁ : ℝ)) = (j : ℝ) := by
    push_cast
    ring
  simp only [e1, e2] at h1
  have hceil : ∀ i : ℕ, ⌈(3 * (i : ℝ)) / 4⌉₊ ≤ i := fun i => by
    rw [Nat.ceil_le]
    have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    linarith
  refine le_mul_sum_of_ofReal_le (s := Finset.range (j + 1)) (by linarith)
    (fun i : ℕ => (3 : ℝ) ^ (-(κ₀ * ((j : ℝ) - i))))
    (fun i : ℕ => K * (δ (n₁ + ⌈(3 * (i : ℝ)) / 4⌉₊) ^ 2 +
      (3 : ℝ) ^ (-(θ * ((i : ℝ) - ⌈(3 * (i : ℝ)) / 4⌉₊)))))
    (fun i : ℕ => δ (n₁ + i) - δ (n₁ + j)) (fun i : ℕ => v (n₁ + i))
    (fun i _ => Real.rpow_nonneg (by norm_num) _)
    (fun i _ => mul_nonneg hK (add_nonneg (sq_nonneg _) (Real.rpow_nonneg (by norm_num) _)))
    (fun i hi => sub_nonneg.2 (hδ (by have := Finset.mem_range.1 hi; omega)))
    (Real.rpow_nonneg (by norm_num) _) (fun i hi => ?_) h1
  have hi' : i ≤ j := by
    have := Finset.mem_range.1 hi
    omega
  have hv' := hv (n₁ + ⌈(3 * (i : ℝ)) / 4⌉₊) (n₁ + i) (by omega) (by have := hceil i; omega)
  have e3 : (((n₁ + i : ℕ) : ℝ) - ((n₁ + ⌈(3 * (i : ℝ)) / 4⌉₊ : ℕ) : ℝ)) =
      (i : ℝ) - ⌈(3 * (i : ℝ)) / 4⌉₊ := by
    push_cast
    ring
  rw [e3] at hv'
  exact hv'

end LatticeHC

end
