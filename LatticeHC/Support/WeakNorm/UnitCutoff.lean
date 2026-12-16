import LatticeHC.Support.WeakNorm.MultiscalePoincareCube
import LatticeHC.Support.WeakNorm.Nesting
import LatticeHC.Support.WeakNorm.OscConst
import LatticeHC.Support.WeakNorm.OscCutoffScale
import LatticeHC.Support.WeakNorm.OscField
import LatticeHC.Support.WeakNorm.UnitTerm

/-!
# The unit-scale term of the duality for the cutoff field

For `F(e) = (φ(src e) − m)∇ψ(e)` with `|∇ψ| ≤ C₁ 3^{−n}`, `|∇²ψ| ≤ C₂ 3^{−2n}` and any edge
field `G`, the average over the unit cells of `□_n` of `cubeAvg(F G) − (F)·(G)` is at most
`A (cubeAvg|∇φ|² 9^{−n} + avg|φ − m|² 81^{−n})^{1/2} cubeAvg(G²)^{1/2}`: subtracting a constant
field on each cell leaves the covariance unchanged, then Cauchy–Schwarz, the constant-field
comparison and the Poincaré inequality on a unit cell.
-/

open LatticeProb Finset

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- **Cauchy–Schwarz for the face-weighted average**: the face-weighted average of a product is
at most the product of the roots of the face-weighted averages of the squares. -/
theorem abs_cubeAvg_mul_le_sqrt_mul_sqrt (z : Site d) (L : ℕ) (H G : Edge d → ℝ) :
    |cubeAvg z L (fun e => H e * G e)| ≤
      Real.sqrt (cubeAvg z L (fun e => H e ^ 2)) * Real.sqrt (cubeAvg z L (fun e => G e ^ 2)) := by
  have hcs := sq_sum_mul_mul_le (edgesOf z L) (faceWeight z L) H G
    fun e _ => faceWeight_nonneg z L e
  have hc : 0 ≤ ((L : ℝ) ^ d)⁻¹ := by positivity
  rw [← Real.sqrt_mul (cubeAvg_nonneg z L _ fun e => sq_nonneg _)]
  refine Real.abs_le_sqrt ?_
  unfold cubeAvg
  generalize ∑ e ∈ edgesOf z L, faceWeight z L e * (H e * G e) = S at hcs ⊢
  generalize ∑ e ∈ edgesOf z L, faceWeight z L e * H e ^ 2 = A at hcs ⊢
  generalize ∑ e ∈ edgesOf z L, faceWeight z L e * G e ^ 2 = B at hcs ⊢
  generalize ((L : ℝ) ^ d)⁻¹ = c at hc ⊢
  calc (c * S) ^ 2 = c ^ 2 * S ^ 2 := by ring
    _ ≤ c ^ 2 * (A * B) := mul_le_mul_of_nonneg_left hcs (sq_nonneg c)
    _ = _ := by ring

/-- The face-weighted average is additive in the difference of two edge functions. -/
theorem cubeAvg_sub (z : Site d) (L : ℕ) (f g : Edge d → ℝ) :
    cubeAvg z L (fun e => f e - g e) = cubeAvg z L f - cubeAvg z L g := by
  unfold cubeAvg
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun e _ => by ring

/-- On a unit cube, the face-weighted average of the product of a constant field `K_{e.2}` with `G`
is the dot product of `K` with the block mean of `G`. -/
theorem cubeAvg_one_const_mul (z : Site d) (K : Fin d → ℝ) (G : Edge d → ℝ) :
    cubeAvg z 1 (fun e => K e.2 * G e) = K ⬝ᵥ blockMean z 1 G := by
  rw [cubeAvg_one_eq_sum_dir]
  simp only [dotProduct, blockMean, Nat.cast_one, one_pow, inv_one, one_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [(Finset.mem_filter.1 he).2]
  ring

/-- **Subtracting a constant field leaves the covariance on a unit cube unchanged**:
`cubeAvg(F G) − (F)·(G) = cubeAvg((F − K_{e.2}) G) − (F − K_{e.2})·(G)`. -/
theorem cov_eq_cov_sub_const_field (z : Site d) (F G : Edge d → ℝ) (K : Fin d → ℝ) :
    cubeAvg z 1 (fun e => F e * G e) - blockMean z 1 F ⬝ᵥ blockMean z 1 G =
      cubeAvg z 1 (fun e => (F e - K e.2) * G e) -
        blockMean z 1 (fun e => F e - K e.2) ⬝ᵥ blockMean z 1 G := by
  have h1 : cubeAvg z 1 (fun e => (F e - K e.2) * G e) =
      cubeAvg z 1 (fun e => F e * G e) - cubeAvg z 1 (fun e => K e.2 * G e) := by
    rw [← cubeAvg_sub]
    congr 1
    funext e
    ring
  rw [h1, cubeAvg_one_const_mul, blockMean_sub_const_field z le_rfl, sub_dotProduct]
  ring

/-- **The covariance on a unit cube is bounded by the distance to a constant field**:
`|cubeAvg(F G) − (F)·(G)| ≤ 2 cubeAvg|F − K_{e.2}|²^{1/2} cubeAvg(G²)^{1/2}`. -/
theorem abs_cov_le_sqrt_cubeAvg_sub_const_field (z : Site d) (F G : Edge d → ℝ)
    (K : Fin d → ℝ) :
    |cubeAvg z 1 (fun e => F e * G e) - blockMean z 1 F ⬝ᵥ blockMean z 1 G| ≤
      2 * (Real.sqrt (cubeAvg z 1 (fun e => (F e - K e.2) ^ 2)) *
        Real.sqrt (cubeAvg z 1 (fun e => G e ^ 2))) := by
  rw [cov_eq_cov_sub_const_field z F G K]
  have h1 := abs_cubeAvg_mul_le_sqrt_mul_sqrt z 1 (fun e => F e - K e.2) G
  have h2 := abs_dotProduct_le_sqrt_mul_sqrt (blockMean z 1 (fun e => F e - K e.2))
    (blockMean z 1 G)
  have h3 := Real.sqrt_le_sqrt (dotProduct_blockMean_self_le_cubeAvg z le_rfl
    (fun e => F e - K e.2))
  have h4 := Real.sqrt_le_sqrt (dotProduct_blockMean_self_le_cubeAvg z le_rfl G)
  have h5 : Real.sqrt (blockMean z 1 (fun e => F e - K e.2) ⬝ᵥ
      blockMean z 1 (fun e => F e - K e.2)) * Real.sqrt (blockMean z 1 G ⬝ᵥ blockMean z 1 G) ≤
      Real.sqrt (cubeAvg z 1 (fun e => (F e - K e.2) ^ 2)) *
        Real.sqrt (cubeAvg z 1 (fun e => G e ^ 2)) :=
    mul_le_mul h3 h4 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have h6 := abs_sub (cubeAvg z 1 (fun e => (F e - K e.2) * G e))
    (blockMean z 1 (fun e => F e - K e.2) ⬝ᵥ blockMean z 1 G)
  linarith

/-- The mean square of the block means at scale `0` of a unit cube `P + {0, 1}^d` is the squared
norm of the block mean. -/
theorem blockSq_zero_zero (P : Site d) (G : Edge d → ℝ) :
    blockSq P 0 0 G = blockMean P 1 G ⬝ᵥ blockMean P 1 G := by
  have h0 : triadicCorner P 0 0 = P := by
    funext i
    simp [triadicCorner]
  simp [blockSq, blockPair, triadicIndex_zero, h0]

/-- **The Poincaré inequality on a unit cell**: for `Q = P + {0, 1}^d`,
`Σ_{x ∈ Q} (u x − ū)² ≤ C_P cubeAvg_Q |∇u|²` (the multiscale Poincaré inequality at scale `0`, in
which both terms are at most `cubeAvg_Q |∇u|²`). -/
theorem exists_sum_sq_sub_vertexMean_le_cubeAvg :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Site d) (u : Site d → ℝ),
      ∑ x ∈ latticeCube P 1, (u x - vertexMean P 1 u) ^ 2 ≤
        C * cubeAvg P 1 (fun e => (u e.tgt - u e.src) ^ 2) := by
  obtain ⟨CP, hCP, hP⟩ := exists_sum_sq_sub_vertexMean_le_multiscale (d := d)
  refine ⟨4 * CP, by positivity, fun P u => ?_⟩
  have h := hP P 0 u
  simp only [pow_zero, zero_add, Finset.range_one, Finset.sum_singleton, one_pow, inv_one,
    one_mul] at h
  rw [blockSq_zero_zero] at h
  have hb := dotProduct_blockMean_self_le_cubeAvg P le_rfl (fun e => u e.tgt - u e.src)
  have hsq := Real.sqrt_le_sqrt hb
  have ha : 0 ≤ cubeAvg P 1 (fun e => (u e.tgt - u e.src) ^ 2) :=
    cubeAvg_nonneg _ _ _ fun e => sq_nonneg _
  have hs := Real.sq_sqrt ha
  generalize cubeAvg P 1 (fun e => (u e.tgt - u e.src) ^ 2) = a at h hsq ha hs ⊢
  have hs0 := Real.sqrt_nonneg (blockMean P 1 (fun e => u e.tgt - u e.src) ⬝ᵥ
    blockMean P 1 (fun e => u e.tgt - u e.src))
  generalize Real.sqrt (blockMean P 1 (fun e => u e.tgt - u e.src) ⬝ᵥ
    blockMean P 1 (fun e => u e.tgt - u e.src)) = s at h hsq hs0
  have h1 : (s + Real.sqrt a) ^ 2 ≤ 4 * a := by
    nlinarith [Real.sqrt_nonneg a]
  calc _ ≤ _ := h
    _ ≤ CP * (4 * a) := mul_le_mul_of_nonneg_left h1 hCP
    _ = _ := by ring

/-- For `D ≥ 0` and `N > 0`: if `S ≤ CP * a` and `w ≤ v`, then
`2 * (C₁ / N) ^ 2 * (D * S) + 2 * D * w * (D * C₂ / N ^ 2) ^ 2` is at most
`2 * D * C₁ ^ 2 * CP * (a / N ^ 2) + 2 * D ^ 3 * C₂ ^ 2 * (v / N ^ 4)`. -/
theorem cutoff_unit_cell_bound_le_of_le_mul {D C₁ C₂ CP N S a v w : ℝ} (hD : 0 ≤ D) (hN : 0 < N)
    (hS : S ≤ CP * a) (hw : w ≤ v) :
    2 * (C₁ / N) ^ 2 * (D * S) + 2 * D * w * (D * C₂ / N ^ 2) ^ 2 ≤
      2 * D * C₁ ^ 2 * CP * (a / N ^ 2) + 2 * D ^ 3 * C₂ ^ 2 * (v / N ^ 4) := by
  have h1 : 2 * (C₁ / N) ^ 2 * (D * S) ≤ 2 * (C₁ / N) ^ 2 * (D * (CP * a)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS hD) (by positivity)
  have h2 : 2 * D * w * (D * C₂ / N ^ 2) ^ 2 ≤ 2 * D * v * (D * C₂ / N ^ 2) ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw (by positivity)) (sq_nonneg _)
  have e1 : 2 * (C₁ / N) ^ 2 * (D * (CP * a)) = 2 * D * C₁ ^ 2 * CP * (a / N ^ 2) := by
    field_simp
  have e2 : 2 * D * v * (D * C₂ / N ^ 2) ^ 2 = 2 * D ^ 3 * C₂ ^ 2 * (v / N ^ 4) := by
    field_simp
  linarith

/-- **The covariance on one unit cell for the cutoff field**: for `F(e) = (φ(src e) − m)∇ψ(e)`,
`|cubeAvg(F G) − (F)·(G)|` is at most
`2 (2 d C₁² C_P cubeAvg|∇φ|² 9^{−n} + 2 d³ C₂² Σ_{x ∈ Q} (φ x − m)² 81^{−n})^{1/2}
cubeAvg(G²)^{1/2}`, where `C_P` is the Poincaré constant of the unit cell: subtract the constant
field `(φ̄ − m)∇ψ(corner)` and apply Cauchy–Schwarz, `cubeAvg_sq_cutoffField_sub_le` with `L = 1`
and the Poincaré inequality on the cell. -/
theorem abs_unit_cell_cov_cutoffField_le (P : Site d) (n : ℕ) (φ ψ : Site d → ℝ)
    (m C₁ C₂ CP : ℝ) (G : Edge d → ℝ)
    (hψ1 : ∀ x (i : Fin d), |ψ (x + unit i) - ψ x| ≤ C₁ / (3 : ℝ) ^ n)
    (hψ2 : ∀ x (i j : Fin d), |secondDiff ψ i j x| ≤ C₂ / ((3 : ℝ) ^ n) ^ 2)
    (hP : ∑ x ∈ latticeCube P 1, (φ x - vertexMean P 1 φ) ^ 2 ≤
      CP * cubeAvg P 1 (fun e => (φ e.tgt - φ e.src) ^ 2)) :
    |cubeAvg P 1 (fun e => (φ e.src - m) * (ψ e.tgt - ψ e.src) * G e) -
        blockMean P 1 (fun e => (φ e.src - m) * (ψ e.tgt - ψ e.src)) ⬝ᵥ blockMean P 1 G| ≤
      2 * (Real.sqrt (2 * d * C₁ ^ 2 * CP *
            (cubeAvg P 1 (fun e => (φ e.tgt - φ e.src) ^ 2) / ((3 : ℝ) ^ n) ^ 2) +
          2 * d ^ 3 * C₂ ^ 2 * ((∑ x ∈ latticeCube P 1, (φ x - m) ^ 2) / ((3 : ℝ) ^ n) ^ 4)) *
        Real.sqrt (cubeAvg P 1 (fun e => G e ^ 2))) := by
  have hcN : ((3 ^ n : ℕ) : ℝ) = (3 : ℝ) ^ n := by push_cast; rfl
  have h3 := cubeAvg_sq_cutoffField_sub_le P 1 (3 ^ n) φ ψ m (vertexMean P 1 φ) C₁ C₂
    (by rw [hcN]; exact hψ1) (by rw [hcN]; exact hψ2)
  rw [hcN] at h3
  simp only [Nat.cast_one, one_pow, inv_one, mul_one] at h3
  have h4 := sq_vertexMean_sub_le P (L := 1) one_pos φ m
  simp only [Nat.cast_one, one_pow, inv_one, one_mul] at h4
  have hcell := cutoff_unit_cell_bound_le_of_le_mul (C₁ := C₁) (C₂ := C₂) (Nat.cast_nonneg d)
    (by positivity : (0 : ℝ) < (3 : ℝ) ^ n) hP h4
  refine (abs_cov_le_sqrt_cubeAvg_sub_const_field P
    (fun e => (φ e.src - m) * (ψ e.tgt - ψ e.src)) G
    (fun j => (vertexMean P 1 φ - m) * (ψ (P + unit j) - ψ P))).trans ?_
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt (h3.trans hcell)) (Real.sqrt_nonneg _)) (by norm_num)

/-- **Averaging a bound by a product of roots**: if `|c_i| ≤ 2 √X_i √b_i` for `X, b ≥ 0`, the
average of `c` over a finite set is at most twice the product of the roots of the averages of `X`
and `b` (Cauchy–Schwarz for sums). -/
theorem abs_avg_le_two_mul_sqrt_avg_mul_sqrt_avg {ι : Type*} (s : Finset ι) (c X b : ι → ℝ)
    (hX : ∀ i, 0 ≤ X i) (hb : ∀ i, 0 ≤ b i)
    (hc : ∀ i ∈ s, |c i| ≤ 2 * (Real.sqrt (X i) * Real.sqrt (b i))) :
    |(s.card : ℝ)⁻¹ * ∑ i ∈ s, c i| ≤
      2 * (Real.sqrt ((s.card : ℝ)⁻¹ * ∑ i ∈ s, X i) *
        Real.sqrt ((s.card : ℝ)⁻¹ * ∑ i ∈ s, b i)) := by
  have hN0 : 0 ≤ (s.card : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  have hsqN := Real.mul_self_sqrt hN0
  generalize (s.card : ℝ)⁻¹ = N at hN0 hsqN ⊢
  calc |N * ∑ i ∈ s, c i| = N * |∑ i ∈ s, c i| := by rw [abs_mul, abs_of_nonneg hN0]
    _ ≤ N * ∑ i ∈ s, 2 * (Real.sqrt (X i) * Real.sqrt (b i)) :=
        mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hc)) hN0
    _ = N * (2 * ∑ i ∈ s, Real.sqrt (X i) * Real.sqrt (b i)) := by rw [← Finset.mul_sum]
    _ ≤ N * (2 * (Real.sqrt (∑ i ∈ s, X i) * Real.sqrt (∑ i ∈ s, b i))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Real.sum_sqrt_mul_sqrt_le s hX hb) (by norm_num)) hN0
    _ = _ := by
        rw [Real.sqrt_mul hN0, Real.sqrt_mul hN0]
        linear_combination (-2 * Real.sqrt (∑ i ∈ s, X i) * Real.sqrt (∑ i ∈ s, b i)) * hsqN

/-- For `α, β, M, T, V ≥ 0` and `N > 0`: if `v ≤ M * V`, then
`α * (T / N ^ 2) + β * (v / N ^ 4) ≤ (α + β * M) * (T / N ^ 2 + V / N ^ 4)`. -/
theorem cutoff_unit_term_le_mul_add_of_le_mul {α β M T V v N : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hM : 0 ≤ M) (hT : 0 ≤ T) (hV : 0 ≤ V) (hN : 0 < N) (hv : v ≤ M * V) :
    α * (T / N ^ 2) + β * (v / N ^ 4) ≤ (α + β * M) * (T / N ^ 2 + V / N ^ 4) := by
  have h1 : 0 ≤ T / N ^ 2 := by positivity
  have h2 : 0 ≤ V / N ^ 4 := by positivity
  have h3 : v / N ^ 4 ≤ M * (V / N ^ 4) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hv (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left h3 hβ, mul_nonneg hα h2, mul_nonneg (mul_nonneg hβ hM) h1]

/-- **The unit-scale term of the duality for the cutoff field**: for
`F(e) = (φ(src e) − m)∇ψ(e)` with `|∇ψ| ≤ C₁ 3^{−n}`, `|∇²ψ| ≤ C₂ 3^{−2n}` and any edge field `G`,
the average over the unit cells of `□_n` of the covariance `cubeAvg(F G) − (F)·(G)` is at most
`A (cubeAvg|∇φ|² 9^{−n} + avg_{□_n}|φ − m|² 81^{−n})^{1/2} cubeAvg(G²)^{1/2}`: on each cell
subtract the constant field `(φ̄ − m)∇ψ(corner)` (which leaves the covariance unchanged), apply
Cauchy–Schwarz, `cubeAvg_sq_cutoffField_sub_le` with `L = 1`, and the multiscale Poincaré
inequality on a unit cell. -/
theorem exists_abs_unit_term_cutoffField_le (C₁ C₂ : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (n : ℕ) (φ ψ : Site d → ℝ) (m : ℝ) (G : Edge d → ℝ),
      (∀ x (i : Fin d), |ψ (x + unit i) - ψ x| ≤ C₁ / (3 : ℝ) ^ n) →
      (∀ x (i j : Fin d), |secondDiff ψ i j x| ≤ C₂ / ((3 : ℝ) ^ n) ^ 2) →
      |((triadicIndex d n).card : ℝ)⁻¹ * ∑ y ∈ triadicIndex d n,
          (cubeAvg (triadicCorner 0 0 y) 1
              (fun e => (φ e.src - m) * (ψ e.tgt - ψ e.src) * G e) -
            blockMean (triadicCorner 0 0 y) 1 (fun e => (φ e.src - m) * (ψ e.tgt - ψ e.src)) ⬝ᵥ
              blockMean (triadicCorner 0 0 y) 1 G)| ≤
        A * Real.sqrt (cubeAvg 0 (3 ^ n) (fun e => (φ e.tgt - φ e.src) ^ 2) / ((3 : ℝ) ^ n) ^ 2 +
            (((3 : ℝ) ^ n) ^ d)⁻¹ * ∑ x ∈ latticeCube (0 : Site d) (3 ^ n), (φ x - m) ^ 2 /
              ((3 : ℝ) ^ n) ^ 4) *
          Real.sqrt (cubeAvg 0 (3 ^ n) (fun e => G e ^ 2)) := by
  obtain ⟨CP, hCP, hP⟩ := exists_sum_sq_sub_vertexMean_le_cubeAvg (d := d)
  refine ⟨2 * Real.sqrt (2 * d * C₁ ^ 2 * CP + 2 * d ^ 3 * C₂ ^ 2 * 2 ^ d), by positivity, ?_⟩
  intro n φ ψ m G hψ1 hψ2
  have hN : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
  have hXnn : ∀ y : Fin d → ℕ, 0 ≤ 2 * d * C₁ ^ 2 * CP *
      (cubeAvg (triadicCorner 0 0 y) 1 (fun e => (φ e.tgt - φ e.src) ^ 2) / ((3 : ℝ) ^ n) ^ 2) +
        2 * d ^ 3 * C₂ ^ 2 * ((∑ x ∈ latticeCube (triadicCorner 0 0 y) 1, (φ x - m) ^ 2) /
          ((3 : ℝ) ^ n) ^ 4) := fun y =>
    add_nonneg (mul_nonneg (by positivity) (div_nonneg
      (cubeAvg_nonneg _ _ _ fun e => sq_nonneg _) (by positivity)))
      (mul_nonneg (by positivity) (div_nonneg (Finset.sum_nonneg fun x _ => sq_nonneg _)
        (by positivity)))
  have hbnn : ∀ y : Fin d → ℕ, 0 ≤ cubeAvg (triadicCorner 0 0 y) 1 (fun e => G e ^ 2) :=
    fun y => cubeAvg_nonneg _ _ _ fun e => sq_nonneg _
  refine (abs_avg_le_two_mul_sqrt_avg_mul_sqrt_avg (triadicIndex d n) _ _ _ hXnn hbnn
    (fun y _ => abs_unit_cell_cov_cutoffField_le (triadicCorner 0 0 y) n φ ψ m C₁ C₂ CP G
      hψ1 hψ2 (hP _ _))).trans ?_
  have hcard : ((triadicIndex d n).card : ℝ) = ((3 : ℝ) ^ n) ^ d := by
    rw [card_triadicIndex_eq_pow]
    push_cast
    rfl
  have hca := avg_cubeAvg_triadicCorner_eq (0 : Site d) (n := n) (k := 0) (Nat.zero_le n)
    (fun e => (φ e.tgt - φ e.src) ^ 2)
  have hcb := avg_cubeAvg_triadicCorner_eq (0 : Site d) (n := n) (k := 0) (Nat.zero_le n)
    (fun e => G e ^ 2)
  simp only [pow_zero, Nat.sub_zero] at hca hcb
  have hsum := sum_sum_latticeCube_triadicCorner_zero_le n (fun x => (φ x - m) ^ 2)
    (fun x => sq_nonneg _)
  have havgX : ((triadicIndex d n).card : ℝ)⁻¹ * ∑ y ∈ triadicIndex d n,
      (2 * d * C₁ ^ 2 * CP *
        (cubeAvg (triadicCorner 0 0 y) 1 (fun e => (φ e.tgt - φ e.src) ^ 2) / ((3 : ℝ) ^ n) ^ 2) +
        2 * d ^ 3 * C₂ ^ 2 * ((∑ x ∈ latticeCube (triadicCorner 0 0 y) 1, (φ x - m) ^ 2) /
          ((3 : ℝ) ^ n) ^ 4)) =
      2 * d * C₁ ^ 2 * CP * (cubeAvg 0 (3 ^ n) (fun e => (φ e.tgt - φ e.src) ^ 2) /
          ((3 : ℝ) ^ n) ^ 2) +
        2 * d ^ 3 * C₂ ^ 2 * ((((triadicIndex d n).card : ℝ)⁻¹ * ∑ y ∈ triadicIndex d n,
          ∑ x ∈ latticeCube (triadicCorner 0 0 y) 1, (φ x - m) ^ 2) / ((3 : ℝ) ^ n) ^ 4) := by
    rw [← hca]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
    ring
  have hv : ((triadicIndex d n).card : ℝ)⁻¹ * ∑ y ∈ triadicIndex d n,
      ∑ x ∈ latticeCube (triadicCorner 0 0 y) 1, (φ x - m) ^ 2 ≤
      2 ^ d * ((((3 : ℝ) ^ n) ^ d)⁻¹ * ∑ x ∈ latticeCube (0 : Site d) (3 ^ n), (φ x - m) ^ 2) := by
    rw [hcard]
    calc _ ≤ (((3 : ℝ) ^ n) ^ d)⁻¹ * (2 ^ d * ∑ x ∈ latticeCube (0 : Site d) (3 ^ n),
          (φ x - m) ^ 2) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = _ := by ring
  have hW : (((3 : ℝ) ^ n) ^ d)⁻¹ * ∑ x ∈ latticeCube (0 : Site d) (3 ^ n),
      (φ x - m) ^ 2 / ((3 : ℝ) ^ n) ^ 4 =
      ((((3 : ℝ) ^ n) ^ d)⁻¹ * ∑ x ∈ latticeCube (0 : Site d) (3 ^ n), (φ x - m) ^ 2) /
        ((3 : ℝ) ^ n) ^ 4 := by
    rw [← Finset.sum_div]
    ring
  have hT : 0 ≤ cubeAvg 0 (3 ^ n) (fun e => (φ e.tgt - φ e.src) ^ 2) :=
    cubeAvg_nonneg _ _ _ fun e => sq_nonneg _
  have hV : 0 ≤ (((3 : ℝ) ^ n) ^ d)⁻¹ * ∑ x ∈ latticeCube (0 : Site d) (3 ^ n), (φ x - m) ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => sq_nonneg _)
  have h1 := cutoff_unit_term_le_mul_add_of_le_mul (α := 2 * d * C₁ ^ 2 * CP)
    (β := 2 * d ^ 3 * C₂ ^ 2) (M := 2 ^ d) (by positivity) (by positivity) (by positivity)
    hT hV hN hv
  have h2 := Real.sqrt_le_sqrt h1
  rw [Real.sqrt_mul (by positivity)] at h2
  rw [havgX, hcb, hW]
  calc _ ≤ 2 * ((Real.sqrt (2 * d * C₁ ^ 2 * CP + 2 * d ^ 3 * C₂ ^ 2 * 2 ^ d) *
        Real.sqrt (cubeAvg 0 (3 ^ n) (fun e => (φ e.tgt - φ e.src) ^ 2) / ((3 : ℝ) ^ n) ^ 2 +
          ((((3 : ℝ) ^ n) ^ d)⁻¹ * ∑ x ∈ latticeCube (0 : Site d) (3 ^ n), (φ x - m) ^ 2) /
            ((3 : ℝ) ^ n) ^ 4)) * Real.sqrt (cubeAvg 0 (3 ^ n) (fun e => G e ^ 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _))
          (by norm_num)
    _ = _ := by ring

end LatticeHC

end
