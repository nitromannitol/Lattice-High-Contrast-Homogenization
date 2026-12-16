import LatticeHC.Support.WeakNorm.ChildrenPointwise
import LatticeHC.Support.WeakNorm.Pairing

/-!
# Coarse majorants of the scale sums

The scale sums `g_n` and `j_n` of the gradient and flux of the optimizer difference on `□_n` are
bounded by majorants built from the coarse matrices of its triadic subcubes, the `J` values and
the extreme conductances only (`blockSq_optimizer_le` at every scale; at unit scale
`|∇φ|² ≤ c^{−1}·c|∇φ|²`, `|c∇φ|² ≤ c·c|∇φ|²`, `ℰ_□(φ) = 2J_□`). The majorants are measurable in
the conductances, so the div–curl inequality can be integrated.
-/

open LatticeProb Matrix Finset

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- The largest trace of `B_Q` over the subcubes `Q` of scale `k` of `□_n` (zero if none). -/
def maxTraceB (c : Edge d → ℝ) (hc : ∀ e, 0 < c e) (n k : ℕ) : ℝ :=
  ((triadicIndex d (n - k)).sup fun y =>
    (coarseB c (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc e)).trace.toNNReal : NNReal)

/-- The largest trace of `A_Q` over the subcubes `Q` of scale `k` of `□_n` (zero if none). -/
def maxTraceA (c : Edge d → ℝ) (hc : ∀ e, 0 < c e) (n k : ℕ) : ℝ :=
  ((triadicIndex d (n - k)).sup fun y =>
    (coarseA c (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc e)).trace.toNNReal : NNReal)

/-- The additivity defect `avg_{Q ∈ P_k(□_n)} J_Q − J_{□_n}`. -/
def jDefect (c : Edge d → ℝ) (hc : ∀ e, 0 < c e) (n k : ℕ) (p q : Fin d → ℝ) : ℝ :=
  ((triadicIndex d (n - k)).card : ℝ)⁻¹ * ∑ y ∈ triadicIndex d (n - k),
      jValue c (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc e) p q -
    jValue c 0 (3 ^ n) (fun e _ => hc e) p q

/-- The coarse majorant of `gradScaleSum n ∇φ` for the optimizer difference `φ` on `□_n`:
`Σ_{k≤n} 3^{−(n−k)}(2 avg_Q|B_Q q − p|² + 4 maxTraceB · jDefect) + 3^{−n} max_e c_e^{−1} 2J_□`. -/
def gradMajorant (c : Edge d → ℝ) (hc : ∀ e, 0 < c e) (n : ℕ) (p q : Fin d → ℝ) : ℝ :=
  ∑ k ∈ range (n + 1),
      (2 * (((triadicIndex d (n - k)).card : ℝ)⁻¹ * ∑ y ∈ triadicIndex d (n - k),
          (coarseB c (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc e) *ᵥ q - p) ⬝ᵥ
            (coarseB c (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc e) *ᵥ q - p)) +
        4 * maxTraceB c hc n k * jDefect c hc n k p q) / (3 : ℝ) ^ (n - k) +
    ((edgesOf (0 : Site d) (3 ^ n)).sup fun e => (c e)⁻¹.toNNReal : NNReal) *
      (2 * jValue c 0 (3 ^ n) (fun e _ => hc e) p q) / (3 : ℝ) ^ n

/-- The coarse majorant of `fluxScaleSum n (c∇φ)` for the optimizer difference `φ` on `□_n`:
`Σ_{k≤n} 3^{−(n−k)/2}(2 avg_Q|q − A_Q p|² + 4 maxTraceA · jDefect) + 3^{−n} max_e c_e 2J_□`. -/
def fluxMajorant (c : Edge d → ℝ) (hc : ∀ e, 0 < c e) (n : ℕ) (p q : Fin d → ℝ) : ℝ :=
  ∑ k ∈ range (n + 1),
      (2 * (((triadicIndex d (n - k)).card : ℝ)⁻¹ * ∑ y ∈ triadicIndex d (n - k),
          (q - coarseA c (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc e) *ᵥ p) ⬝ᵥ
            (q - coarseA c (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc e) *ᵥ p)) +
        4 * maxTraceA c hc n k * jDefect c hc n k p q) / Real.sqrt 3 ^ (n - k) +
    ((edgesOf (0 : Site d) (3 ^ n)).sup fun e => (c e).toNNReal : NNReal) *
      (2 * jValue c 0 (3 ^ n) (fun e _ => hc e) p q) / (3 : ℝ) ^ n

/-- Each trace of `B_Q` over a subcube of scale `k` of `□_n` is at most `maxTraceB`. -/
theorem trace_coarseB_le_maxTraceB (c : Edge d → ℝ) (hc : ∀ e, 0 < c e) (n k : ℕ)
    {y : Fin d → ℕ} (hy : y ∈ triadicIndex d (n - k)) :
    (coarseB c (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc e)).trace ≤ maxTraceB c hc n k := by
  unfold maxTraceB
  exact (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.2 (Finset.le_sup (f := fun y =>
    (coarseB c (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc e)).trace.toNNReal) hy))

/-- Each trace of `A_Q` over a subcube of scale `k` of `□_n` is at most `maxTraceA`. -/
theorem trace_coarseA_le_maxTraceA (c : Edge d → ℝ) (hc : ∀ e, 0 < c e) (n k : ℕ)
    {y : Fin d → ℕ} (hy : y ∈ triadicIndex d (n - k)) :
    (coarseA c (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc e)).trace ≤ maxTraceA c hc n k := by
  unfold maxTraceA
  exact (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.2 (Finset.le_sup (f := fun y =>
    (coarseA c (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc e)).trace.toNNReal) hy))

/-- The face-weighted average of `|∇u|²` is at most `max_e c_e^{-1}` times the cube energy. -/
theorem cubeAvg_gradSq_le_sup_mul_cubeEnergy (c : Edge d → ℝ) (hc : ∀ e, 0 < c e) (z : Site d)
    (L : ℕ) (u : Site d → ℝ) :
    cubeAvg z L (fun e => (u e.tgt - u e.src) ^ 2) ≤
      ((edgesOf z L).sup fun e => (c e)⁻¹.toNNReal : NNReal) * cubeEnergy c z L u := by
  unfold cubeAvg cubeEnergy
  have hK : 0 ≤ ((L : ℝ) ^ d)⁻¹ := by positivity
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ hK
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun e he => ?_
  have h1 : (c e)⁻¹ ≤ ((edgesOf z L).sup fun e => (c e)⁻¹.toNNReal : NNReal) :=
    (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.2 (Finset.le_sup (f := fun e =>
      (c e)⁻¹.toNNReal) he))
  have h2 : 0 ≤ faceWeight z L e * c e * (u e.tgt - u e.src) ^ 2 :=
    mul_nonneg (mul_nonneg (faceWeight_nonneg z L e) (hc e).le) (sq_nonneg _)
  have h3 : faceWeight z L e * (u e.tgt - u e.src) ^ 2 =
      (c e)⁻¹ * (faceWeight z L e * c e * (u e.tgt - u e.src) ^ 2) := by
    have := (hc e).ne'
    field_simp
  rw [h3]
  exact mul_le_mul_of_nonneg_right h1 h2

/-- The face-weighted average of `|c∇u|²` is at most `max_e c_e` times the cube energy. -/
theorem cubeAvg_fluxSq_le_sup_mul_cubeEnergy (c : Edge d → ℝ) (hc : ∀ e, 0 < c e) (z : Site d)
    (L : ℕ) (u : Site d → ℝ) :
    cubeAvg z L (fun e => (c e * (u e.tgt - u e.src)) ^ 2) ≤
      ((edgesOf z L).sup fun e => (c e).toNNReal : NNReal) * cubeEnergy c z L u := by
  unfold cubeAvg cubeEnergy
  have hK : 0 ≤ ((L : ℝ) ^ d)⁻¹ := by positivity
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ hK
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun e he => ?_
  have h1 : c e ≤ ((edgesOf z L).sup fun e => (c e).toNNReal : NNReal) :=
    (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.2 (Finset.le_sup (f := fun e =>
      (c e).toNNReal) he))
  have h2 : 0 ≤ faceWeight z L e * c e * (u e.tgt - u e.src) ^ 2 :=
    mul_nonneg (mul_nonneg (faceWeight_nonneg z L e) (hc e).le) (sq_nonneg _)
  have h3 : faceWeight z L e * (c e * (u e.tgt - u e.src)) ^ 2 =
      c e * (faceWeight z L e * c e * (u e.tgt - u e.src) ^ 2) := by
    ring
  rw [h3]
  exact mul_le_mul_of_nonneg_right h1 h2

/-- **The scale sums of the optimizer difference are bounded by coarse majorants**: given
optimizer pairs on `□_n` and on all its triadic subcubes, `gradScaleSum n ∇φ ≤ gradMajorant` and
`fluxScaleSum n (c∇φ) ≤ fluxMajorant` (`blockSq_optimizer_le` at every scale; at unit scale
`|∇φ|² ≤ c^{−1}·c|∇φ|²`, `|c∇φ|² ≤ c·c|∇φ|²` and `ℰ_□(φ) = 2J_□`). -/
theorem scaleSums_le_majorants (c : Edge d → ℝ) (hc : ∀ e, 0 < c e) (n : ℕ)
    (p q : Fin d → ℝ) (uN uD : Site d → ℝ)
    (huv : IsOptimizerPair c 0 (3 ^ n) (fun e _ => hc e) p q uN uD)
    (uNs uDs : ℕ → (Fin d → ℕ) → Site d → ℝ)
    (huvs : ∀ k y, IsOptimizerPair c (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc e) p q
      (uNs k y) (uDs k y)) :
    gradScaleSum n (fun e => (uN e.tgt - uD e.tgt) - (uN e.src - uD e.src)) ≤
        gradMajorant c hc n p q ∧
      fluxScaleSum n (fun e => c e * ((uN e.tgt - uD e.tgt) - (uN e.src - uD e.src))) ≤
        fluxMajorant c hc n p q := by
  classical
  have hn : 1 ≤ 3 ^ n := Nat.one_le_pow _ _ (by norm_num)
  have hE := huv.cubeEnergy_eq hn
  have hS := cubeAvg_gradSq_le_sup_mul_cubeEnergy c hc 0 (3 ^ n) (fun y => uN y - uD y)
  have hS' := cubeAvg_fluxSq_le_sup_mul_cubeEnergy c hc 0 (3 ^ n) (fun y => uN y - uD y)
  rw [hE] at hS hS'
  have h3n : (0 : ℝ) ≤ (3 : ℝ) ^ n := by positivity
  have hk : ∀ k ∈ range (n + 1), k ≤ n := fun k hk => Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  constructor
  · unfold gradScaleSum gradMajorant
    refine add_le_add (Finset.sum_le_sum fun k hk' => ?_) (div_le_div_of_nonneg_right hS h3n)
    have h := (blockSq_optimizer_le c hc (hk k hk') p q uN uD huv (uNs k) (uDs k) (huvs k)
      (maxTraceB c hc n k) (maxTraceA c hc n k)
      (fun y hy => trace_coarseB_le_maxTraceB c hc n k hy)
      (fun y hy => trace_coarseA_le_maxTraceA c hc n k hy)).1
    unfold jDefect
    exact div_le_div_of_nonneg_right h (by positivity)
  · unfold fluxScaleSum fluxMajorant
    refine add_le_add (Finset.sum_le_sum fun k hk' => ?_) (div_le_div_of_nonneg_right hS' h3n)
    have h := (blockSq_optimizer_le c hc (hk k hk') p q uN uD huv (uNs k) (uDs k) (huvs k)
      (maxTraceB c hc n k) (maxTraceA c hc n k)
      (fun y hy => trace_coarseB_le_maxTraceB c hc n k hy)
      (fun y hy => trace_coarseA_le_maxTraceA c hc n k hy)).2
    unfold jDefect
    exact div_le_div_of_nonneg_right h (by positivity)

end LatticeHC

end
