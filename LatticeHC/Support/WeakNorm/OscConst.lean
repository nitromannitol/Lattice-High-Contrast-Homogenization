import LatticeHC.Support.WeakNorm.MultiscalePoincare

/-!
# Block oscillation against a constant field

On a cube of side `3^{k+1}` with children of
side `3^k`, the mean square deviation of the children's block means of `F` from the cube's is at
most `4 cubeAvg |F − K_{e.2}|²` for every constant vector `K` (the block mean of a constant field is
the constant, the block mean is controlled by the average of the square, and the face weights add
over the children).
-/

open LatticeProb

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- **The block mean of a constant-in-position field is the constant**: for `L ≥ 1` the block mean
of the field `e ↦ K e.2` is `K`, since in each direction the face weights add up to `L^d`
(`sum_faceWeight_eq`). -/
theorem blockMean_const_field (z : Site d) {L : ℕ} (hL : 1 ≤ L) (K : Fin d → ℝ) :
    blockMean z L (fun e => K e.2) = K := by
  funext j
  have hLd : ((L : ℝ) ^ d) ≠ 0 := by
    have : (0 : ℝ) < L := by exact_mod_cast hL
    positivity
  have hfilter : ∑ e ∈ (edgesOf z L).filter (fun e => e.2 = j), faceWeight z L e * K e.2 =
      K j * ∑ e ∈ (edgesOf z L).filter (fun e => e.2 = j), faceWeight z L e := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [(Finset.mem_filter.1 he).2]
    ring
  rw [blockMean, hfilter, sum_faceWeight_eq z hL j]
  field_simp

/-- **The block mean is affine in the field**: subtracting the constant field `e ↦ K e.2`
subtracts `K` from the block mean (for `L ≥ 1`). -/
theorem blockMean_sub_const_field (z : Site d) {L : ℕ} (hL : 1 ≤ L) (F : Edge d → ℝ)
    (K : Fin d → ℝ) :
    blockMean z L (fun e => F e - K e.2) = blockMean z L F - K := by
  funext j
  have h := congrFun (blockMean_const_field z hL K) j
  simp only [blockMean, Pi.sub_apply] at h ⊢
  rw [← h, ← mul_sub, ← Finset.sum_sub_distrib]
  simp only [mul_sub]

/-- **Averages of face-weighted averages over the children**: for the cube
`Q = P + {0, …, 3^{k+1}}^d` with children `Q'' = P + 3^k y' + {0, …, 3^k}^d`, the face-weighted
average of `f` on `Q` is the average over the `3^d` children of their face-weighted averages
(`sum_weighted_edgesOf_children` with `m = 3^k`, `N = 3`). -/
theorem cubeAvg_eq_avg_triadicCorner_children (P : Site d) (k : ℕ) (f : Edge d → ℝ) :
    cubeAvg P (3 ^ (k + 1)) f = ((triadicIndex d 1).card : ℝ)⁻¹ *
      ∑ y' ∈ triadicIndex d 1, cubeAvg (triadicCorner P k y') (3 ^ k) f := by
  have key := sum_weighted_edgesOf_children P (3 ^ k) 3 (Nat.one_le_pow _ _ (by norm_num))
    (by norm_num) f
  have hidx : triadicIndex d 1 = Fintype.piFinset (fun _ : Fin d => Finset.range 3) := by
    simp [triadicIndex]
  have hcard : ((triadicIndex d 1).card : ℝ) = 3 ^ d := by
    rw [card_triadicIndex_eq_pow]
    simp
  have hpow : 3 ^ (k + 1) = 3 ^ k * 3 := pow_succ 3 k
  have hcorner : ∀ y : Fin d → ℕ,
      cubeAvg (triadicCorner P k y) (3 ^ k) f = ((((3 ^ k : ℕ) : ℝ) ^ d)⁻¹) *
        ∑ e ∈ edgesOf (P + fun i => ((3 ^ k : ℕ) : ℤ) * (y i : ℤ)) (3 ^ k),
          faceWeight (P + fun i => ((3 ^ k : ℕ) : ℤ) * (y i : ℤ)) (3 ^ k) e * f e := fun y => rfl
  rw [Finset.sum_congr rfl (fun y _ => hcorner y), ← Finset.mul_sum, hidx, ← key, hpow, cubeAvg,
    ← hidx, hcard]
  push_cast
  rw [mul_pow, mul_inv]
  ring

/-- `|a − b|² ≤ 2|a|² + 2|b|²` for vectors. -/
theorem dotProduct_sub_self_le {n : Type*} [Fintype n] (a b : n → ℝ) :
    (a - b) ⬝ᵥ (a - b) ≤ 2 * (a ⬝ᵥ a) + 2 * (b ⬝ᵥ b) := by
  have h : 2 * (a ⬝ᵥ a) + 2 * (b ⬝ᵥ b) - (a - b) ⬝ᵥ (a - b) = (a + b) ⬝ᵥ (a + b) := by
    simp only [sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add, dotProduct_comm b a]
    ring
  have := dotProduct_self_star_nonneg (a + b)
  simp only [star_trivial] at this
  linarith

/-- **The block oscillation is controlled by the distance to any constant field**: on a cube
`Q = P + {0, …, 3^{k+1}}^d` with children
`Q''` of side `3^k`, for every edge field `F` and constant vector `K`,
`avg_{Q''} |(F)_{Q''} − (F)_Q|² ≤ 4 cubeAvg_Q |F − K_{e.2}|²` (the block mean of the constant field
`K_{e.2}` is `K`, the block mean is controlled by the average of the square, and the face weights
add over the children). -/
theorem avg_sq_blockMean_children_sub_le (P : Site d) (k : ℕ) (F : Edge d → ℝ)
    (K : Fin d → ℝ) :
    ((triadicIndex d 1).card : ℝ)⁻¹ * ∑ y' ∈ triadicIndex d 1,
        (blockMean (triadicCorner P k y') (3 ^ k) F - blockMean P (3 ^ (k + 1)) F) ⬝ᵥ
          (blockMean (triadicCorner P k y') (3 ^ k) F - blockMean P (3 ^ (k + 1)) F) ≤
      4 * cubeAvg P (3 ^ (k + 1)) (fun e => (F e - K e.2) ^ 2) := by
  obtain ⟨H, hH⟩ : ∃ H : Edge d → ℝ, H = fun e => F e - K e.2 := ⟨_, rfl⟩
  have hL1 : 1 ≤ 3 ^ k := Nat.one_le_pow _ _ (by norm_num)
  have hL2 : 1 ≤ 3 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
  have hcard : (0 : ℝ) < ((triadicIndex d 1).card : ℝ) := by
    rw [card_triadicIndex_eq_pow]
    positivity
  have hdiff : ∀ y' : Fin d → ℕ,
      blockMean (triadicCorner P k y') (3 ^ k) F - blockMean P (3 ^ (k + 1)) F =
        blockMean (triadicCorner P k y') (3 ^ k) H - blockMean P (3 ^ (k + 1)) H := by
    intro y'
    rw [hH, blockMean_sub_const_field _ hL1, blockMean_sub_const_field _ hL2]
    abel
  have hrhs : (fun e : Edge d => (F e - K e.2) ^ 2) = fun e => H e ^ 2 := by
    rw [hH]
  rw [hrhs]
  have hchild := cubeAvg_eq_avg_triadicCorner_children P k (fun e => H e ^ 2)
  have hsum : ∑ y' ∈ triadicIndex d 1, cubeAvg (triadicCorner P k y') (3 ^ k) (fun e => H e ^ 2) =
      ((triadicIndex d 1).card : ℝ) * cubeAvg P (3 ^ (k + 1)) (fun e => H e ^ 2) := by
    rw [hchild, ← mul_assoc, mul_inv_cancel₀ hcard.ne', one_mul]
  have hbound : ∀ y' ∈ triadicIndex d 1,
      (blockMean (triadicCorner P k y') (3 ^ k) F - blockMean P (3 ^ (k + 1)) F) ⬝ᵥ
          (blockMean (triadicCorner P k y') (3 ^ k) F - blockMean P (3 ^ (k + 1)) F) ≤
        2 * cubeAvg (triadicCorner P k y') (3 ^ k) (fun e => H e ^ 2) +
          2 * cubeAvg P (3 ^ (k + 1)) (fun e => H e ^ 2) := by
    intro y' _
    rw [hdiff y']
    refine (dotProduct_sub_self_le _ _).trans ?_
    have h1 := dotProduct_blockMean_self_le_cubeAvg (triadicCorner P k y') hL1 H
    have h2 := dotProduct_blockMean_self_le_cubeAvg P hL2 H
    linarith
  calc _ ≤ ((triadicIndex d 1).card : ℝ)⁻¹ * ∑ y' ∈ triadicIndex d 1,
        (2 * cubeAvg (triadicCorner P k y') (3 ^ k) (fun e => H e ^ 2) +
          2 * cubeAvg P (3 ^ (k + 1)) (fun e => H e ^ 2)) := by
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum hbound) (inv_nonneg.2 hcard.le)
    _ = 4 * cubeAvg P (3 ^ (k + 1)) (fun e => H e ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum, Finset.sum_const, nsmul_eq_mul]
        generalize ((triadicIndex d 1).card : ℝ) = n at hcard ⊢
        field_simp
        ring

end LatticeHC

end
