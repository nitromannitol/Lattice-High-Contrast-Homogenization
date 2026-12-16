import LatticeHC.Support.Analysis.CauchySchwarz
import LatticeHC.Support.WeakNorm.MultiscalePoincareCube
import LatticeHC.Support.WeakNorm.Nesting
import LatticeHC.Support.WeakNorm.OscConst
import LatticeHC.Support.WeakNorm.OscField

/-!
# The block oscillation of the cutoff field at one scale

For `F(e) = (φ(src e) − m)∇ψ(e)` on `□_n`
with `|∇ψ| ≤ C₁ 3^{−n}` and `|∇²ψ| ≤ C₂ 3^{−2n}`, at every scale `k < n`, `blockOsc_k(F) ≤ A (3^k
Σ_{j≤k+1} 3^j blockSq_j(∇φ) 9^{−n} + cubeAvg|∇φ|² 9^{−n} + 9^k 81^{−n} avg|φ − m|²)`: compare `F` on
each cube of scale `k+1` with a constant field, bound the oscillation of `φ` there by the multiscale
Poincaré inequality, and average (block averages nest; each vertex lies in at most `2^d` cubes).
-/

open LatticeProb Finset

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- The geometric sum `Σ_{j<m} 3^j` is `(3^m − 1)/2`. -/
theorem two_mul_sum_range_pow_three (m : ℕ) :
    2 * ∑ j ∈ range m, (3 : ℝ) ^ j = 3 ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

/-- **The square of the multiscale norm**: for `b ≥ 0` and `c ≥ 0`,
`(Σ_{j≤k+1} 3^j √b_j + √c)² ≤ 9 · 3^k Σ_{j≤k+1} 3^j b_j + 2c` (Cauchy–Schwarz and
`Σ_{j≤k+1} 3^j ≤ (9/2) 3^k`). -/
theorem sq_multiscale_sum_le (k : ℕ) (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j) (c : ℝ) (hc : 0 ≤ c) :
    (∑ j ∈ range (k + 2), (3 : ℝ) ^ j * Real.sqrt (b j) + Real.sqrt c) ^ 2 ≤
      9 * (3 : ℝ) ^ k * ∑ j ∈ range (k + 2), (3 : ℝ) ^ j * b j + 2 * c := by
  have hcs := sq_sum_mul_sqrt_le (range (k + 2)) (fun j => (3 : ℝ) ^ j) b
    (fun j => by positivity) hb
  have hgeom : ∑ j ∈ range (k + 2), (3 : ℝ) ^ j ≤ 9 / 2 * 3 ^ k := by
    have h := two_mul_sum_range_pow_three (k + 2)
    have : (3 : ℝ) ^ (k + 2) = 9 * 3 ^ k := by ring
    rw [this] at h
    have hk : (0 : ℝ) < 3 ^ k := by positivity
    linarith
  have hB : 0 ≤ ∑ j ∈ range (k + 2), (3 : ℝ) ^ j * b j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (hb j)
  have h1 : (∑ j ∈ range (k + 2), (3 : ℝ) ^ j) * ∑ j ∈ range (k + 2), (3 : ℝ) ^ j * b j ≤
      9 / 2 * 3 ^ k * ∑ j ∈ range (k + 2), (3 : ℝ) ^ j * b j :=
    mul_le_mul_of_nonneg_right hgeom hB
  generalize ∑ j ∈ range (k + 2), (3 : ℝ) ^ j * Real.sqrt (b j) = a at hcs ⊢
  generalize ∑ j ∈ range (k + 2), (3 : ℝ) ^ j * b j = B at hcs h1 ⊢
  have hs : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc
  nlinarith [sq_nonneg (a - Real.sqrt c)]

/-- The mean square of the block means is nonnegative. -/
theorem blockSq_nonneg (Z : Site d) (n k : ℕ) (G : Edge d → ℝ) : 0 ≤ blockSq Z n k G :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (sum_dotProduct_self_nonneg _ _)

/-- The vertex weights are nonnegative. -/
theorem vertexWeight_nonneg (N : ℕ) (y : Site d) : 0 ≤ vertexWeight N y := by
  unfold vertexWeight
  positivity

/-- The vertex weights are at most `1`. -/
theorem vertexWeight_le_one (N : ℕ) (y : Site d) : vertexWeight N y ≤ 1 := by
  unfold vertexWeight
  exact pow_le_one₀ (by norm_num) (by norm_num)

/-- **The vertex mean is within the mean square of any constant**: the vertex-weighted mean is an
average against the probability weights `w/L^d`, so by Cauchy–Schwarz and `w ≤ 1`,
`(ū − m)² ≤ L^{-d} Σ_{x ∈ Q} (u x − m)²`. -/
theorem sq_vertexMean_sub_le (P : Site d) {L : ℕ} (hL : 0 < L) (u : Site d → ℝ) (m : ℝ) :
    (vertexMean P L u - m) ^ 2 ≤ ((L : ℝ) ^ d)⁻¹ * ∑ x ∈ latticeCube P L, (u x - m) ^ 2 := by
  have hLd : (0 : ℝ) < (L : ℝ) ^ d := by positivity
  have hW : ∑ x ∈ latticeCube P L, vertexWeight L (x - P) = (L : ℝ) ^ d := by
    rw [sum_latticeCube_translate P L]
    simp only [add_sub_cancel_left]
    exact sum_vertexWeight_eq L hL
  have hmean : vertexMean P L u - m =
      ((L : ℝ) ^ d)⁻¹ * ∑ x ∈ latticeCube P L, vertexWeight L (x - P) * (u x - m) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hW]
    rw [vertexMean]
    field_simp
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (latticeCube P L)
    (fun x => Real.sqrt (vertexWeight L (x - P)))
    (fun x => Real.sqrt (vertexWeight L (x - P)) * (u x - m))
  have h1 : ∀ x, Real.sqrt (vertexWeight L (x - P)) *
      (Real.sqrt (vertexWeight L (x - P)) * (u x - m)) = vertexWeight L (x - P) * (u x - m) :=
    fun x => by rw [← mul_assoc, Real.mul_self_sqrt (vertexWeight_nonneg _ _)]
  have h2 : ∀ x, Real.sqrt (vertexWeight L (x - P)) ^ 2 = vertexWeight L (x - P) :=
    fun x => Real.sq_sqrt (vertexWeight_nonneg _ _)
  have h3 : ∀ x, (Real.sqrt (vertexWeight L (x - P)) * (u x - m)) ^ 2 =
      vertexWeight L (x - P) * (u x - m) ^ 2 := fun x => by
    rw [mul_pow, h2]
  simp only [h1, h2, h3, hW] at hcs
  have h4 : ∑ x ∈ latticeCube P L, vertexWeight L (x - P) * (u x - m) ^ 2 ≤
      ∑ x ∈ latticeCube P L, (u x - m) ^ 2 :=
    Finset.sum_le_sum fun x _ => mul_le_of_le_one_left (sq_nonneg _) (vertexWeight_le_one _ _)
  have h5 : (∑ x ∈ latticeCube P L, vertexWeight L (x - P) * (u x - m)) ^ 2 ≤
      (L : ℝ) ^ d * ∑ x ∈ latticeCube P L, (u x - m) ^ 2 :=
    hcs.trans (mul_le_mul_of_nonneg_left h4 hLd.le)
  rw [hmean, mul_pow, inv_pow]
  generalize ∑ x ∈ latticeCube P L, vertexWeight L (x - P) * (u x - m) = a at h5 ⊢
  generalize ∑ x ∈ latticeCube P L, (u x - m) ^ 2 = b at h5 ⊢
  generalize (L : ℝ) ^ d = c at hLd h5 ⊢
  have : (c ^ 2)⁻¹ * a ^ 2 ≤ (c ^ 2)⁻¹ * (c * b) :=
    mul_le_mul_of_nonneg_left h5 (by positivity)
  refine this.trans (le_of_eq ?_)
  field_simp

/-- For `D, CP ≥ 0`: if `inner ≤ 4 * cc`, `cc ≤ 2 * a ^ 2 * (D * Ld * T1) + 2 * D * Y * b ^ 2`,
`Ld * T1 ≤ CP * s2`, `s2 ≤ U` and `Y ≤ Ld * T2`, then
`inner ≤ 8 * D * a ^ 2 * CP * U + 8 * D * b ^ 2 * (Ld * T2)`. -/
theorem cutoff_cube_le_eight_mul_add_of_le_four_mul {D a b CP Ld T1 T2 Y inner cc s2 U : ℝ}
    (hD : 0 ≤ D) (hCP : 0 ≤ CP) (hinner : inner ≤ 4 * cc)
    (hcc : cc ≤ 2 * a ^ 2 * (D * Ld * T1) + 2 * D * Y * b ^ 2)
    (hX : Ld * T1 ≤ CP * s2) (hS : s2 ≤ U) (hY : Y ≤ Ld * T2) :
    inner ≤ 8 * D * a ^ 2 * CP * U + 8 * D * b ^ 2 * (Ld * T2) := by
  have h1 : 8 * D * a ^ 2 * (Ld * T1) ≤ 8 * D * a ^ 2 * (CP * U) :=
    mul_le_mul_of_nonneg_left (hX.trans (mul_le_mul_of_nonneg_left hS hCP)) (by positivity)
  have h2 : 8 * D * b ^ 2 * Y ≤ 8 * D * b ^ 2 * (Ld * T2) :=
    mul_le_mul_of_nonneg_left hY (by positivity)
  nlinarith [h1, h2]

/-- The face-weighted average of a nonnegative edge function is nonnegative. -/
theorem cubeAvg_nonneg (z : Site d) (L : ℕ) (f : Edge d → ℝ) (hf : ∀ e, 0 ≤ f e) :
    0 ≤ cubeAvg z L f :=
  mul_nonneg (by positivity)
    (Finset.sum_nonneg fun e _ => mul_nonneg (faceWeight_nonneg z L e) (hf e))

/-- **The oscillation of the cutoff field on the children of one cube**: for
`F(e) = (φ(src e) − m)∇ψ(e)` on the cube `Q = P + {0, …, 3^{k+1}}^d`, the mean
square deviation of the block means of `F` on the children of `Q` from that on `Q` is at most
`8 d (C₁/3^n)² C_P (9 · 3^k Σ_{j≤k+1} 3^j blockSq_Q^j(∇φ) + 2 cubeAvg_Q |∇φ|²) +
8 d (d 3^{k+1} C₂/9^n)² 3^{-d(k+1)} Σ_{x∈Q} (φ x − m)²`, where `C_P` is the Poincaré constant of
`Q`. -/
theorem avg_sq_blockMean_children_cutoffField_le (P : Site d) (n k : ℕ) (φ ψ : Site d → ℝ)
    (m C₁ C₂ CP : ℝ) (F : Edge d → ℝ) (hF : ∀ e, F e = (φ e.src - m) * (ψ e.tgt - ψ e.src))
    (hCP : 0 ≤ CP) (hψ1 : ∀ x (i : Fin d), |ψ (x + unit i) - ψ x| ≤ C₁ / (3 : ℝ) ^ n)
    (hψ2 : ∀ x (i j : Fin d), |secondDiff ψ i j x| ≤ C₂ / ((3 : ℝ) ^ n) ^ 2)
    (hP : ((((3 : ℝ) ^ (k + 1)) ^ d)⁻¹ *
        ∑ x ∈ latticeCube P (3 ^ (k + 1)), (φ x - vertexMean P (3 ^ (k + 1)) φ) ^ 2) ≤
      CP * (∑ j ∈ range (k + 2), (3 : ℝ) ^ j *
          Real.sqrt (blockSq P (k + 1) j (fun e => φ e.tgt - φ e.src)) +
        Real.sqrt (cubeAvg P (3 ^ (k + 1)) (fun e => (φ e.tgt - φ e.src) ^ 2))) ^ 2) :
    ((triadicIndex d 1).card : ℝ)⁻¹ * ∑ y' ∈ triadicIndex d 1,
        (blockMean (triadicCorner P k y') (3 ^ k) F - blockMean P (3 ^ (k + 1)) F) ⬝ᵥ
          (blockMean (triadicCorner P k y') (3 ^ k) F - blockMean P (3 ^ (k + 1)) F) ≤
      8 * d * (C₁ / (3 : ℝ) ^ n) ^ 2 * CP *
          (9 * (3 : ℝ) ^ k * ∑ j ∈ range (k + 2), (3 : ℝ) ^ j *
              blockSq P (k + 1) j (fun e => φ e.tgt - φ e.src) +
            2 * cubeAvg P (3 ^ (k + 1)) (fun e => (φ e.tgt - φ e.src) ^ 2)) +
        8 * d * (d * (3 : ℝ) ^ (k + 1) * C₂ / ((3 : ℝ) ^ n) ^ 2) ^ 2 *
          ((((3 : ℝ) ^ (k + 1)) ^ d)⁻¹ *
            ∑ x ∈ latticeCube P (3 ^ (k + 1)), (φ x - m) ^ 2) := by
  have hFe : F = fun e => (φ e.src - m) * (ψ e.tgt - ψ e.src) := funext hF
  subst hFe
  have hcN : ((3 ^ n : ℕ) : ℝ) = (3 : ℝ) ^ n := by push_cast; rfl
  have hcL : ((3 ^ (k + 1) : ℕ) : ℝ) = (3 : ℝ) ^ (k + 1) := by push_cast; rfl
  have h2 := avg_sq_blockMean_children_sub_le P k (fun e => (φ e.src - m) * (ψ e.tgt - ψ e.src))
    (fun j => (vertexMean P (3 ^ (k + 1)) φ - m) * (ψ (P + unit j) - ψ P))
  have h3 := cubeAvg_sq_cutoffField_sub_le P (3 ^ (k + 1)) (3 ^ n) φ ψ m
    (vertexMean P (3 ^ (k + 1)) φ) C₁ C₂ (by rw [hcN]; exact hψ1) (by rw [hcN]; exact hψ2)
  rw [hcN, hcL] at h3
  have h4 := sq_vertexMean_sub_le P (L := 3 ^ (k + 1)) (by positivity) φ m
  rw [hcL] at h4
  have hS := sq_multiscale_sum_le k
    (fun j => blockSq P (k + 1) j (fun e => φ e.tgt - φ e.src)) (fun j => blockSq_nonneg _ _ _ _)
    (cubeAvg P (3 ^ (k + 1)) (fun e => (φ e.tgt - φ e.src) ^ 2))
    (cubeAvg_nonneg _ _ _ fun e => sq_nonneg _)
  exact cutoff_cube_le_eight_mul_add_of_le_four_mul (Nat.cast_nonneg d) hCP h2 h3 hP hS h4

/-- Averaging an affine combination over a finite family: the average of
`α (A Σ_j w_j bs_y(j) + 2 ca_y) + β z_y` over `y ∈ s` is the same combination of the averages. -/
theorem avg_affine_sum_eq {ι : Type*} (s : Finset ι) (R : Finset ℕ) (α β A : ℝ) (w : ℕ → ℝ)
    (bs : ι → ℕ → ℝ) (ca z : ι → ℝ) :
    (s.card : ℝ)⁻¹ * ∑ y ∈ s, (α * (A * ∑ j ∈ R, w j * bs y j + 2 * ca y) + β * z y) =
      α * (A * ∑ j ∈ R, w j * ((s.card : ℝ)⁻¹ * ∑ y ∈ s, bs y j) +
          2 * ((s.card : ℝ)⁻¹ * ∑ y ∈ s, ca y)) + β * ((s.card : ℝ)⁻¹ * ∑ y ∈ s, z y) := by
  have h : ∑ y ∈ s, (α * (A * ∑ j ∈ R, w j * bs y j + 2 * ca y) + β * z y) =
      α * (A * ∑ j ∈ R, w j * ∑ y ∈ s, bs y j + 2 * ∑ y ∈ s, ca y) + β * ∑ y ∈ s, z y := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
  have h2 : ∑ j ∈ R, w j * ((s.card : ℝ)⁻¹ * ∑ y ∈ s, bs y j) =
      (s.card : ℝ)⁻¹ * ∑ j ∈ R, w j * ∑ y ∈ s, bs y j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h, h2]
  ring

/-- **Averaging the mean squares over the cubes of scale `k + 1`**: the average over
`Q_y = 3^{k+1} y + {0, …, 3^{k+1}}^d`, `y ∈ {0, …, 3^{n−k−1} − 1}^d`, of the mean square of
`φ − m` on `Q_y` is at most `2^d` times that on `{0, …, 3^n}^d` (each vertex lies in at most `2^d`
cubes `Q_y`, and the `3^{d(n−k−1)}` cubes have `3^{d(k+1)}` vertices-worth of volume each). -/
theorem avg_sq_sub_latticeCube_triadicCorner_le {n k : ℕ} (hkn : k < n) (φ : Site d → ℝ)
    (m : ℝ) :
    ((triadicIndex d (n - (k + 1))).card : ℝ)⁻¹ * ∑ y ∈ triadicIndex d (n - (k + 1)),
        ((((3 : ℝ) ^ (k + 1)) ^ d)⁻¹ *
          ∑ x ∈ latticeCube (triadicCorner 0 (k + 1) y) (3 ^ (k + 1)), (φ x - m) ^ 2) ≤
      2 ^ d * ((((3 : ℝ) ^ n) ^ d)⁻¹ * ∑ x ∈ latticeCube (0 : Site d) (3 ^ n), (φ x - m) ^ 2) := by
  have hsum := sum_sum_latticeCube_triadicCorner_le hkn (fun x => (φ x - m) ^ 2)
    (fun x => sq_nonneg _)
  have hcard : ((triadicIndex d (n - (k + 1))).card : ℝ) * ((3 : ℝ) ^ (k + 1)) ^ d =
      ((3 : ℝ) ^ n) ^ d := by
    rw [card_triadicIndex_eq_pow]
    push_cast
    rw [← mul_pow, ← pow_add, Nat.sub_add_cancel (by omega)]
  rw [← Finset.mul_sum, ← mul_assoc, ← mul_inv, hcard]
  calc _ ≤ ((((3 : ℝ) ^ n) ^ d)⁻¹ * (2 ^ d *
        ∑ x ∈ latticeCube (0 : Site d) (3 ^ n), (φ x - m) ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

/-- **The block oscillation of the cutoff field, given the Poincaré inequality on every cube**:
averaging the one-cube bound
`avg_sq_blockMean_children_cutoffField_le` over the cubes `Q_y` of scale `k + 1` of `□_n`. -/
theorem blockOsc_cutoffField_le_of_poincare {n k : ℕ} (hkn : k < n) (φ ψ : Site d → ℝ)
    (m C₁ C₂ CP : ℝ) (hCP : 0 ≤ CP)
    (hψ1 : ∀ x (i : Fin d), |ψ (x + unit i) - ψ x| ≤ C₁ / (3 : ℝ) ^ n)
    (hψ2 : ∀ x (i j : Fin d), |secondDiff ψ i j x| ≤ C₂ / ((3 : ℝ) ^ n) ^ 2)
    (hP : ∀ P : Site d, ((((3 : ℝ) ^ (k + 1)) ^ d)⁻¹ *
        ∑ x ∈ latticeCube P (3 ^ (k + 1)), (φ x - vertexMean P (3 ^ (k + 1)) φ) ^ 2) ≤
      CP * (∑ j ∈ range (k + 2), (3 : ℝ) ^ j *
          Real.sqrt (blockSq P (k + 1) j (fun e => φ e.tgt - φ e.src)) +
        Real.sqrt (cubeAvg P (3 ^ (k + 1)) (fun e => (φ e.tgt - φ e.src) ^ 2))) ^ 2) :
    blockOsc 0 n k (fun e => (φ e.src - m) * (ψ e.tgt - ψ e.src)) ≤
      8 * d * (C₁ / (3 : ℝ) ^ n) ^ 2 * CP *
          (9 * (3 : ℝ) ^ k * ∑ j ∈ range (k + 2), (3 : ℝ) ^ j *
              blockSq 0 n j (fun e => φ e.tgt - φ e.src) +
            2 * cubeAvg 0 (3 ^ n) (fun e => (φ e.tgt - φ e.src) ^ 2)) +
        8 * d * (d * (3 : ℝ) ^ (k + 1) * C₂ / ((3 : ℝ) ^ n) ^ 2) ^ 2 *
          (2 ^ d * ((((3 : ℝ) ^ n) ^ d)⁻¹ *
            ∑ x ∈ latticeCube (0 : Site d) (3 ^ n), (φ x - m) ^ 2)) := by
  have hcard : (0 : ℝ) < ((triadicIndex d (n - (k + 1))).card : ℝ) := by
    rw [card_triadicIndex_eq_pow]
    positivity
  have hper := fun y (_ : y ∈ triadicIndex d (n - (k + 1))) =>
    avg_sq_blockMean_children_cutoffField_le (triadicCorner 0 (k + 1) y) n k φ ψ m C₁ C₂ CP _
      (fun e => rfl) hCP hψ1 hψ2 (hP _)
  unfold blockOsc
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper) (inv_nonneg.2 hcard.le)).trans ?_
  refine (avg_affine_sum_eq (triadicIndex d (n - (k + 1))) (range (k + 2))
    (8 * d * (C₁ / (3 : ℝ) ^ n) ^ 2 * CP)
    (8 * d * (d * (3 : ℝ) ^ (k + 1) * C₂ / ((3 : ℝ) ^ n) ^ 2) ^ 2)
    (9 * (3 : ℝ) ^ k) (fun j => (3 : ℝ) ^ j)
    (fun y j => blockSq (triadicCorner 0 (k + 1) y) (k + 1) j (fun e => φ e.tgt - φ e.src))
    (fun y => cubeAvg (triadicCorner 0 (k + 1) y) (3 ^ (k + 1)) (fun e => (φ e.tgt - φ e.src) ^ 2))
    (fun y => (((3 : ℝ) ^ (k + 1)) ^ d)⁻¹ *
      ∑ x ∈ latticeCube (triadicCorner 0 (k + 1) y) (3 ^ (k + 1)), (φ x - m) ^ 2)).le.trans ?_
  have hbs : ∀ j ∈ range (k + 2),
      ((triadicIndex d (n - (k + 1))).card : ℝ)⁻¹ * ∑ y ∈ triadicIndex d (n - (k + 1)),
        blockSq (triadicCorner 0 (k + 1) y) (k + 1) j (fun e => φ e.tgt - φ e.src) =
      blockSq 0 n j (fun e => φ e.tgt - φ e.src) := fun j hj =>
    avg_blockSq_triadicCorner_eq 0 (by simpa [Nat.lt_succ_iff] using hj) (by omega) _
  have hca := avg_cubeAvg_triadicCorner_eq (0 : Site d) (n := n) (k := k + 1) (by omega)
    (fun e => (φ e.tgt - φ e.src) ^ 2)
  have hz := avg_sq_sub_latticeCube_triadicCorner_le hkn φ m
  simp only [Finset.sum_congr rfl fun j hj => congrArg (fun t => (3 : ℝ) ^ j * t) (hbs j hj), hca]
  exact add_le_add_right (mul_le_mul_of_nonneg_left hz (by positivity)) _

/-- For `D, E, CP, S, T, V ≥ 0` and `N, t > 0`, the quantity
`8 * D * (C₁ / N) ^ 2 * CP * (9 * t * S + 2 * T) + 8 * D * (D * (t * 3) * C₂ / N ^ 2) ^ 2 * (E * V)`
is at most `(88 * D * C₁ ^ 2 * CP + 72 * D ^ 3 * E * C₂ ^ 2) *
(t * (S / N ^ 2) + T / N ^ 2 + t ^ 2 * V / N ^ 4)`. -/
theorem cutoff_scale_bound_le_mul_scale_terms (D E C₁ C₂ CP N t S T V : ℝ) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hCP : 0 ≤ CP) (hN : 0 < N) (ht : 0 < t) (hS : 0 ≤ S) (hT : 0 ≤ T) (hV : 0 ≤ V) :
    8 * D * (C₁ / N) ^ 2 * CP * (9 * t * S + 2 * T) +
        8 * D * (D * (t * 3) * C₂ / N ^ 2) ^ 2 * (E * V) ≤
      (88 * D * C₁ ^ 2 * CP + 72 * D ^ 3 * E * C₂ ^ 2) *
        (t * (S / N ^ 2) + T / N ^ 2 + t ^ 2 * V / N ^ 4) := by
  have hX1 : 0 ≤ t * (S / N ^ 2) := by positivity
  have hX2 : 0 ≤ T / N ^ 2 := by positivity
  have hX3 : 0 ≤ t ^ 2 * V / N ^ 4 := by positivity
  have e1 : 8 * D * (C₁ / N) ^ 2 * CP * (9 * t * S + 2 * T) +
        8 * D * (D * (t * 3) * C₂ / N ^ 2) ^ 2 * (E * V) =
      72 * D * C₁ ^ 2 * CP * (t * (S / N ^ 2)) + 16 * D * C₁ ^ 2 * CP * (T / N ^ 2) +
        72 * D ^ 3 * E * C₂ ^ 2 * (t ^ 2 * V / N ^ 4) := by
    field_simp
    ring
  have c1 : 72 * D * C₁ ^ 2 * CP ≤ 88 * D * C₁ ^ 2 * CP + 72 * D ^ 3 * E * C₂ ^ 2 := by
    have : 0 ≤ 16 * D * C₁ ^ 2 * CP + 72 * D ^ 3 * E * C₂ ^ 2 := by positivity
    linarith
  have c2 : 16 * D * C₁ ^ 2 * CP ≤ 88 * D * C₁ ^ 2 * CP + 72 * D ^ 3 * E * C₂ ^ 2 := by
    have : 0 ≤ 72 * D * C₁ ^ 2 * CP + 72 * D ^ 3 * E * C₂ ^ 2 := by positivity
    linarith
  have c3 : 72 * D ^ 3 * E * C₂ ^ 2 ≤ 88 * D * C₁ ^ 2 * CP + 72 * D ^ 3 * E * C₂ ^ 2 := by
    have : 0 ≤ 88 * D * C₁ ^ 2 * CP := by positivity
    linarith
  rw [e1, mul_add, mul_add]
  have := mul_le_mul_of_nonneg_right c1 hX1
  have := mul_le_mul_of_nonneg_right c2 hX2
  have := mul_le_mul_of_nonneg_right c3 hX3
  linarith

/-- **The block oscillation of the cutoff field at one scale**: for
`F(e) = (φ(src e) − m)∇ψ(e)` on `□_n = {0, …, 3^n}^d` with
`|∇ψ| ≤ C₁ 3^{−n}` and `|∇²ψ| ≤ C₂ 3^{−2n}`, at every scale `k < n`,
`blockOsc_k(F) ≤ A (3^k Σ_{j≤k+1} 3^j blockSq_j(∇φ) 9^{−n} + cubeAvg|∇φ|² 9^{−n}
+ 9^k 81^{−n} avg_{□_n}|φ − m|²)`: compare `F` on each cube `Q` of scale `k+1` with the constant
field `(φ̄_Q − m)∇ψ(corner)` (`avg_sq_blockMean_children_sub_le`, `cubeAvg_sq_cutoffField_sub_le`),
bound the oscillation of `φ` on `Q` by the multiscale Poincaré inequality on `Q`, and average over
`Q` (block averages nest; each vertex lies in at most `2^d` cubes `Q`). -/
theorem exists_blockOsc_cutoffField_le (C₁ C₂ : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (n k : ℕ), k < n → ∀ (φ ψ : Site d → ℝ) (m : ℝ),
      (∀ x (i : Fin d), |ψ (x + unit i) - ψ x| ≤ C₁ / (3 : ℝ) ^ n) →
      (∀ x (i j : Fin d), |secondDiff ψ i j x| ≤ C₂ / ((3 : ℝ) ^ n) ^ 2) →
      blockOsc 0 n k (fun e => (φ e.src - m) * (ψ e.tgt - ψ e.src)) ≤
        A * ((3 : ℝ) ^ k * ∑ j ∈ range (k + 2), (3 : ℝ) ^ j *
              blockSq 0 n j (fun e => φ e.tgt - φ e.src) / ((3 : ℝ) ^ n) ^ 2 +
            cubeAvg 0 (3 ^ n) (fun e => (φ e.tgt - φ e.src) ^ 2) / ((3 : ℝ) ^ n) ^ 2 +
            ((3 : ℝ) ^ k) ^ 2 * ((((3 : ℝ) ^ n) ^ d)⁻¹ *
              ∑ x ∈ latticeCube (0 : Site d) (3 ^ n), (φ x - m) ^ 2) / ((3 : ℝ) ^ n) ^ 4) := by
  obtain ⟨CP, hCP, hP⟩ := exists_sum_sq_sub_vertexMean_le_multiscale (d := d)
  refine ⟨88 * d * C₁ ^ 2 * CP + 72 * d ^ 3 * 2 ^ d * C₂ ^ 2, by positivity, ?_⟩
  intro n k hkn φ ψ m hψ1 hψ2
  refine (blockOsc_cutoffField_le_of_poincare hkn φ ψ m C₁ C₂ CP hCP hψ1 hψ2
    (fun P => hP P (k + 1) φ)).trans ?_
  rw [← Finset.sum_div, pow_succ]
  refine cutoff_scale_bound_le_mul_scale_terms d (2 ^ d) C₁ C₂ CP ((3 : ℝ) ^ n) ((3 : ℝ) ^ k) _ _ _
    (Nat.cast_nonneg d) (by positivity) hCP (by positivity) (by positivity)
    (Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (blockSq_nonneg _ _ _ _))
    (cubeAvg_nonneg _ _ _ fun e => sq_nonneg _)
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => sq_nonneg _))

end LatticeHC

end
