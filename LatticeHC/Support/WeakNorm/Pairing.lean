import LatticeHC.Support.WeakNorm.CutoffCube
import LatticeHC.Support.WeakNorm.MultiscaleDuality
import LatticeHC.Support.WeakNorm.MultiscalePoincareCube
import LatticeHC.Support.WeakNorm.Nesting
import LatticeHC.Support.WeakNorm.OscCutoffScale
import LatticeHC.Support.WeakNorm.OscField
import LatticeHC.Support.WeakNorm.ScaleSum
import LatticeHC.Support.WeakNorm.UnitCutoff

/-!
# The cutoff pairing bound

For `φ` harmonic at the vertices of `□_n`
off its vertex boundary and a cutoff `ψ` supported in `{1, …, 3^n − 1}^d` with `|∇ψ| ≤ C₁ 3^{−n}`,
`|∇²ψ| ≤ C₂ 3^{−2n}`, the cutoff-weighted energy of `φ` is at most `C g_n^{1/2} j_n^{1/2}` with `g_n
= Σ_k 3^{−(n−k)} blockSq_k(∇φ) + 3^{−n} cubeAvg|∇φ|²` and `j_n = Σ_k 3^{−(n−k)/2} blockSq_k(c∇φ) +
3^{−n} cubeAvg|c∇φ|²`: the cutoff identity, the multiscale duality, and the bounds of its top, unit-
scale and intermediate terms.
-/

open LatticeProb Finset

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- The multiscale size of a gradient field on `□_n`:
`Σ_{k≤n} 3^{−(n−k)} blockSq_k(G) + 3^{−n} cubeAvg(G²)` (the quantity `g_n`). -/
def gradScaleSum (n : ℕ) (G : Edge d → ℝ) : ℝ :=
  ∑ k ∈ range (n + 1), blockSq 0 n k G / (3 : ℝ) ^ (n - k) +
    cubeAvg 0 (3 ^ n) (fun e => G e ^ 2) / (3 : ℝ) ^ n

/-- The multiscale size of a flux field on `□_n`:
`Σ_{k≤n} 3^{−(n−k)/2} blockSq_k(G) + 3^{−n} cubeAvg(G²)` (the quantity `j_n`). -/
def fluxScaleSum (n : ℕ) (G : Edge d → ℝ) : ℝ :=
  ∑ k ∈ range (n + 1), blockSq 0 n k G / Real.sqrt 3 ^ (n - k) +
    cubeAvg 0 (3 ^ n) (fun e => G e ^ 2) / (3 : ℝ) ^ n

/-- The block oscillation is nonnegative. -/
theorem blockOsc_nonneg (Z : Site d) (n k : ℕ) (F : Edge d → ℝ) : 0 ≤ blockOsc Z n k F :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) <| Finset.sum_nonneg fun _ _ =>
    mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (sum_dotProduct_self_nonneg _ _)

/-- Real bookkeeping for the Poincaré variance: if `a² ≤ (3/2) N B` and
`V ≤ C_P (a + √T)²` with `N ≥ 1`, then `V / N² ≤ 3 C_P (B / N + T / N)`. -/
theorem div_sq_le_of_le_sq_add {N B T V CP a : ℝ} (hN : 1 ≤ N) (hT : 0 ≤ T)
    (hCP : 0 ≤ CP) (ha : a ^ 2 ≤ 3 / 2 * N * B) (hV : V ≤ CP * (a + Real.sqrt T) ^ 2) :
    V / N ^ 2 ≤ 3 * CP * (B / N + T / N) := by
  have hN0 : 0 < N := by linarith
  have hsq : (a + Real.sqrt T) ^ 2 ≤ 3 * N * B + 2 * T := by
    nlinarith [sq_nonneg (a - Real.sqrt T), Real.sq_sqrt hT]
  have h1 : V ≤ CP * (3 * N * B + 2 * T) := hV.trans (mul_le_mul_of_nonneg_left hsq hCP)
  have e1 : (B / N + T / N) * N ^ 2 = (B + T) * N := by
    field_simp
  rw [div_le_iff₀ (by positivity), mul_assoc, e1]
  have h2 : 2 * T ≤ 3 * N * T := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h2 hCP, mul_nonneg hCP hT]

/-- The weighted sum `Σ_{j ≤ n} s_j / 3^(n-j)` equals `3^{-n} Σ_{j ≤ n} 3^j s_j`. -/
theorem sum_div_pow_sub_eq (n : ℕ) (s : ℕ → ℝ) :
    ∑ j ∈ range (n + 1), s j / (3 : ℝ) ^ (n - j) =
      (∑ j ∈ range (n + 1), (3 : ℝ) ^ j * s j) / (3 : ℝ) ^ n := by
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
  have hnj : n - j = m := by omega
  have h3 : (3 : ℝ) ^ n = 3 ^ j * 3 ^ m := by rw [← pow_add, ← hm]
  rw [hnj, h3]
  field_simp

/-- **The Poincaré variance is controlled by the multiscale size of the gradient**: from
`V ≤ C_P (Σ_{j≤n} 3^j √s_j + √T)²` we get `V / 9^n ≤ 3 C_P (Σ_{j≤n} s_j / 3^(n-j) + T / 3^n)`
(Cauchy–Schwarz and `Σ_{j≤n} 3^j ≤ (3/2) 3^n`). -/
theorem div_sq_le_gradScaleSum_of_le_multiscale {n : ℕ} {CP V T : ℝ} {s : ℕ → ℝ}
    (hCP : 0 ≤ CP) (hs : ∀ j, 0 ≤ s j) (hT : 0 ≤ T)
    (hV : V ≤ CP * (∑ j ∈ range (n + 1), (3 : ℝ) ^ j * Real.sqrt (s j) + Real.sqrt T) ^ 2) :
    V / ((3 : ℝ) ^ n) ^ 2 ≤
      3 * CP * (∑ j ∈ range (n + 1), s j / (3 : ℝ) ^ (n - j) + T / (3 : ℝ) ^ n) := by
  have hcs := sq_sum_mul_sqrt_le (range (n + 1)) (fun j => (3 : ℝ) ^ j) s
    (fun j => by positivity) hs
  have hgeom : ∑ j ∈ range (n + 1), (3 : ℝ) ^ j ≤ 3 / 2 * 3 ^ n := by
    have h := two_mul_sum_range_pow_three (n + 1)
    rw [pow_succ] at h
    have hk : (0 : ℝ) < 3 ^ n := by positivity
    linarith
  have hB : 0 ≤ ∑ j ∈ range (n + 1), (3 : ℝ) ^ j * s j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (hs j)
  have h1 : (∑ j ∈ range (n + 1), (3 : ℝ) ^ j) * ∑ j ∈ range (n + 1), (3 : ℝ) ^ j * s j ≤
      3 / 2 * 3 ^ n * ∑ j ∈ range (n + 1), (3 : ℝ) ^ j * s j :=
    mul_le_mul_of_nonneg_right hgeom hB
  have h := div_sq_le_of_le_sq_add (N := (3 : ℝ) ^ n) (one_le_pow₀ (by norm_num)) hT hCP
    (hcs.trans h1) hV
  rw [sum_div_pow_sub_eq]
  exact h

/-- For `A, CP, T, V, Q ≥ 0` and `N ≥ 1`: if `T / N ≤ X`, `V / N ^ 2 ≤ 3 * CP * X` and
`Q / N ≤ Y`, then `A * √(T / N ^ 2 + V / N ^ 4) * √Q ≤ A * √(1 + 3 * CP) * √X * √Y`. -/
theorem unit_term_le_mul_sqrt_mul_sqrt_of_div_le {A CP T V Q X Y N : ℝ} (hA : 0 ≤ A)
    (hCP : 0 ≤ CP) (hN : 1 ≤ N) (hT : 0 ≤ T) (hV : 0 ≤ V) (hQ : 0 ≤ Q) (hTX : T / N ≤ X)
    (hVX : V / N ^ 2 ≤ 3 * CP * X) (hQY : Q / N ≤ Y) :
    A * Real.sqrt (T / N ^ 2 + V / N ^ 4) * Real.sqrt Q ≤
      A * Real.sqrt (1 + 3 * CP) * Real.sqrt X * Real.sqrt Y := by
  have hN0 : 0 < N := by linarith
  have hX : 0 ≤ X := le_trans (by positivity) hTX
  have hK : 0 ≤ 1 + 3 * CP := by positivity
  have h1 : T / N ^ 2 ≤ X / N := by
    have : T / N ^ 2 = T / N / N := by rw [div_div, sq]
    rw [this]
    exact div_le_div_of_nonneg_right hTX hN0.le
  have h2 : V / N ^ 4 ≤ 3 * CP * X / N := by
    have h3 : V / N ^ 4 = V / N ^ 2 / N ^ 2 := by rw [div_div, ← pow_add]
    have h4 : V / N ^ 2 / N ^ 2 ≤ V / N ^ 2 / N := by
      refine div_le_div_of_nonneg_left (by positivity) hN0 ?_
      nlinarith
    rw [h3]
    exact h4.trans (div_le_div_of_nonneg_right hVX hN0.le)
  have h5 : T / N ^ 2 + V / N ^ 4 ≤ (1 + 3 * CP) * X / N := by
    have : (1 + 3 * CP) * X / N = X / N + 3 * CP * X / N := by ring
    rw [this]
    exact add_le_add h1 h2
  have h6 : Q ≤ N * Y := by
    rw [div_le_iff₀ hN0] at hQY
    linarith
  have h7 : (T / N ^ 2 + V / N ^ 4) * Q ≤ (1 + 3 * CP) * X * Y := by
    calc (T / N ^ 2 + V / N ^ 4) * Q ≤ ((1 + 3 * CP) * X / N) * (N * Y) :=
          mul_le_mul h5 h6 hQ (by positivity)
      _ = (1 + 3 * CP) * X * Y := by field_simp
  have h8 : Real.sqrt (T / N ^ 2 + V / N ^ 4) * Real.sqrt Q ≤
      Real.sqrt (1 + 3 * CP) * Real.sqrt X * Real.sqrt Y := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul hK, ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt h7
  calc A * Real.sqrt (T / N ^ 2 + V / N ^ 4) * Real.sqrt Q
      = A * (Real.sqrt (T / N ^ 2 + V / N ^ 4) * Real.sqrt Q) := by ring
    _ ≤ A * (Real.sqrt (1 + 3 * CP) * Real.sqrt X * Real.sqrt Y) :=
      mul_le_mul_of_nonneg_left h8 hA
    _ = _ := by ring

/-- For `C, K ≥ 0`: if `Z ≤ K * X` and `W ≤ Y`, then
`C * √Z * √W ≤ C * √K * √X * √Y`. -/
theorem mul_sqrt_mul_sqrt_le {C Z W K X Y : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) (hZ : Z ≤ K * X)
    (hW : W ≤ Y) : C * Real.sqrt Z * Real.sqrt W ≤ C * Real.sqrt K * Real.sqrt X * Real.sqrt Y := by
  have h1 : Real.sqrt Z ≤ Real.sqrt K * Real.sqrt X := by
    rw [← Real.sqrt_mul hK]
    exact Real.sqrt_le_sqrt hZ
  calc C * Real.sqrt Z * Real.sqrt W ≤ C * (Real.sqrt K * Real.sqrt X) * Real.sqrt Y := by
        gcongr
    _ = _ := by ring

/-- **The mean square of the cutoff field** on `P + {0, …, L}^d`: if the unit steps of `ψ` are at
most `B`, then `cubeAvg |(φ(src e) − m)∇ψ(e)|² ≤ B² d L^{-d} Σ_{x ∈ cube} |φ(x) − m|²`. -/
theorem cubeAvg_sq_cutoffField_le (P : Site d) (L : ℕ) (φ ψ : Site d → ℝ) (m B : ℝ)
    (hψ : ∀ x (i : Fin d), |ψ (x + unit i) - ψ x| ≤ B) :
    cubeAvg P L (fun e => ((φ e.src - m) * (ψ e.tgt - ψ e.src)) ^ 2) ≤
      B ^ 2 * (d * (((L : ℝ) ^ d)⁻¹ * ∑ x ∈ latticeCube P L, (φ x - m) ^ 2)) := by
  have hS := sum_edgesOf_faceWeight_mul_src_le P L (fun x => (φ x - m) ^ 2)
    fun x => sq_nonneg _
  have hpt : ∀ e : Edge d, ((φ e.src - m) * (ψ e.tgt - ψ e.src)) ^ 2 ≤
      B ^ 2 * (φ e.src - m) ^ 2 := by
    intro e
    have h := pow_le_pow_left₀ (abs_nonneg _) (hψ e.1 e.2) 2
    rw [sq_abs] at h
    rw [mul_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
  have hLd : 0 ≤ ((L : ℝ) ^ d)⁻¹ := by positivity
  unfold cubeAvg
  calc ((L : ℝ) ^ d)⁻¹ * ∑ e ∈ edgesOf P L, faceWeight P L e *
        ((φ e.src - m) * (ψ e.tgt - ψ e.src)) ^ 2
      ≤ ((L : ℝ) ^ d)⁻¹ * ∑ e ∈ edgesOf P L, B ^ 2 * (faceWeight P L e * (φ e.src - m) ^ 2) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => ?_) hLd
        calc _ ≤ faceWeight P L e * (B ^ 2 * (φ e.src - m) ^ 2) :=
              mul_le_mul_of_nonneg_left (hpt e) (faceWeight_nonneg P L e)
          _ = _ := by ring
    _ = B ^ 2 * (((L : ℝ) ^ d)⁻¹ * ∑ e ∈ edgesOf P L, faceWeight P L e * (φ e.src - m) ^ 2) := by
        rw [← Finset.mul_sum]
        ring
    _ ≤ B ^ 2 * (((L : ℝ) ^ d)⁻¹ * (d * ∑ x ∈ latticeCube P L, (φ x - m) ^ 2)) := by
        gcongr
    _ = _ := by ring

/-- The block squares at scale `n` of a flux field are bounded by its multiscale size. -/
theorem blockSq_top_le_fluxScaleSum (n : ℕ) (G : Edge d → ℝ) :
    blockSq 0 n n G ≤ fluxScaleSum n G := by
  unfold fluxScaleSum
  have h1 : 0 ≤ ∑ k ∈ range n, blockSq 0 n k G / Real.sqrt 3 ^ (n - k) :=
    Finset.sum_nonneg fun k _ => div_nonneg (blockSq_nonneg _ _ _ _) (by positivity)
  have h2 : 0 ≤ cubeAvg 0 (3 ^ n) (fun e => G e ^ 2) / (3 : ℝ) ^ n :=
    div_nonneg (cubeAvg_nonneg _ _ _ fun e => sq_nonneg _) (by positivity)
  rw [Finset.sum_range_succ]
  simp only [Nat.sub_self, pow_zero, div_one]
  linarith

/-- The sum over scales in the multiscale size of a flux field is at most that size. -/
theorem sum_blockSq_div_le_fluxScaleSum (n : ℕ) (G : Edge d → ℝ) :
    ∑ k ∈ range (n + 1), blockSq 0 n k G / Real.sqrt 3 ^ (n - k) ≤ fluxScaleSum n G :=
  le_add_of_nonneg_right (div_nonneg (cubeAvg_nonneg _ _ _ fun e => sq_nonneg _)
    (by positivity))

/-- The top-scale mean square in the multiscale size of a flux field is at most that size. -/
theorem cubeAvg_sq_div_le_fluxScaleSum (n : ℕ) (G : Edge d → ℝ) :
    cubeAvg 0 (3 ^ n) (fun e => G e ^ 2) / (3 : ℝ) ^ n ≤ fluxScaleSum n G :=
  le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ =>
    div_nonneg (blockSq_nonneg _ _ _ _) (by positivity))

/-- The top-scale mean square in the multiscale size of a gradient field is at most that size. -/
theorem cubeAvg_sq_div_le_gradScaleSum (n : ℕ) (G : Edge d → ℝ) :
    cubeAvg 0 (3 ^ n) (fun e => G e ^ 2) / (3 : ℝ) ^ n ≤ gradScaleSum n G :=
  le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ =>
    div_nonneg (blockSq_nonneg _ _ _ _) (by positivity))

/-- If `L = -A`, `|A - B| ≤ U + S`, `|B| ≤ T₁`, `U ≤ T₂` and `S ≤ T₃`, then
`L ≤ T₁ + T₂ + T₃`. -/
theorem le_of_eq_neg_of_abs_sub_le {L A B U S T₁ T₂ T₃ : ℝ} (hL : L = -A) (h : |A - B| ≤ U + S)
    (hB : |B| ≤ T₁) (hU : U ≤ T₂) (hS : S ≤ T₃) : L ≤ T₁ + T₂ + T₃ := by
  have h1 := neg_le_abs A
  have h2 := abs_sub_abs_le_abs_sub A B
  rw [hL]
  linarith

/-- **The cutoff pairing bound**: for `φ`
harmonic at the vertices of `□_n` off its vertex boundary and a cutoff `ψ` supported in
`{1, …, 3^n − 1}^d` with `|∇ψ| ≤ C₁ 3^{−n}`, `|∇²ψ| ≤ C₂ 3^{−2n}`, the cutoff-weighted energy of
`φ` is at most `C g_n^{1/2} j_n^{1/2}`, with `g_n = gradScaleSum n ∇φ` and
`j_n = fluxScaleSum n (c∇φ)`: the cutoff identity with `m` the vertex-weighted mean of `φ`, the
multiscale duality, and the bounds of the top, unit-scale and intermediate terms. -/
theorem exists_cutoff_energy_le_pairing (C₁ C₂ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (c : Edge d → ℝ) (φ ψ : Site d → ℝ),
      (∀ x ∈ latticeCube (0 : Site d) (3 ^ n), x ∉ vertexBoundary 0 (3 ^ n) →
        condLaplacian c φ x = 0) →
      (∀ x, ψ x ≠ 0 → ∀ i, 1 ≤ x i ∧ x i + 1 ≤ ((3 ^ n : ℕ) : ℤ)) →
      (∀ x (i : Fin d), |ψ (x + unit i) - ψ x| ≤ C₁ / (3 : ℝ) ^ n) →
      (∀ x (i j : Fin d), |secondDiff ψ i j x| ≤ C₂ / ((3 : ℝ) ^ n) ^ 2) →
      cubeAvg 0 (3 ^ n) (fun e => ψ e.tgt * c e * (φ e.tgt - φ e.src) ^ 2) ≤
        C * Real.sqrt (gradScaleSum n (fun e => φ e.tgt - φ e.src)) *
          Real.sqrt (fluxScaleSum n (fun e => c e * (φ e.tgt - φ e.src))) := by
  obtain ⟨Aa, hAa, ha⟩ := exists_blockOsc_cutoffField_le (d := d) C₁ C₂
  obtain ⟨Au, hAu, hu⟩ := exists_abs_unit_term_cutoffField_le (d := d) C₁ C₂
  obtain ⟨Cs, hCs, hsum⟩ := exists_sum_sqrt_mul_sqrt_le_scale_sums Aa hAa
  obtain ⟨CP, hCP, hP⟩ := exists_sum_sq_sub_vertexMean_le_multiscale (d := d)
  have hK1 : 0 ≤ C₁ ^ 2 * d * (3 * CP) := by positivity
  have hK2 : 0 ≤ 1 + 3 * CP := by positivity
  refine ⟨Real.sqrt (C₁ ^ 2 * d * (3 * CP)) + Au * Real.sqrt (1 + 3 * CP) +
    Cs * Real.sqrt (1 + 3 * CP), by positivity, ?_⟩
  intro n c φ ψ hφ hψ hψ1 hψ2
  have hN1 : (1 : ℝ) ≤ (3 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hNr : (((3 ^ n : ℕ)) : ℝ) = (3 : ℝ) ^ n := by push_cast; rfl
  set m : ℝ := vertexMean 0 (3 ^ n) φ with hm
  set F : Edge d → ℝ := fun e => (φ e.src - m) * (ψ e.tgt - ψ e.src) with hF
  set G : Edge d → ℝ := fun e => c e * (φ e.tgt - φ e.src) with hG
  set X : ℝ := gradScaleSum n (fun e => φ e.tgt - φ e.src) with hX
  set Y : ℝ := fluxScaleSum n G with hY
  set V : ℝ := (((3 : ℝ) ^ n) ^ d)⁻¹ * ∑ x ∈ latticeCube (0 : Site d) (3 ^ n), (φ x - m) ^ 2
    with hV
  have hs0 : ∀ j, 0 ≤ blockSq 0 n j (fun e => φ e.tgt - φ e.src) :=
    fun j => blockSq_nonneg _ _ _ _
  have hT0 : 0 ≤ cubeAvg 0 (3 ^ n) (fun e => (φ e.tgt - φ e.src) ^ 2) :=
    cubeAvg_nonneg _ _ _ fun e => sq_nonneg _
  have hV0 : 0 ≤ V := mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => sq_nonneg _)
  have hVP : V / ((3 : ℝ) ^ n) ^ 2 ≤ 3 * CP * X :=
    div_sq_le_gradScaleSum_of_le_multiscale hCP hs0 hT0 (hP 0 n φ)
  have hTX : cubeAvg 0 (3 ^ n) (fun e => (φ e.tgt - φ e.src) ^ 2) / (3 : ℝ) ^ n ≤ X :=
    cubeAvg_sq_div_le_gradScaleSum n _
  -- the top term
  have hB : |blockMean 0 (3 ^ n) F ⬝ᵥ blockMean 0 (3 ^ n) G| ≤
      Real.sqrt (C₁ ^ 2 * d * (3 * CP)) * Real.sqrt X * Real.sqrt Y := by
    refine (abs_dotProduct_le_sqrt_mul_sqrt _ _).trans ?_
    have hFF : blockMean 0 (3 ^ n) F ⬝ᵥ blockMean 0 (3 ^ n) F ≤ C₁ ^ 2 * d * (3 * CP) * X := by
      refine (dotProduct_blockMean_self_le_cubeAvg 0 (Nat.one_le_pow _ _ (by norm_num)) F).trans ?_
      have h3 := cubeAvg_sq_cutoffField_le (0 : Site d) (3 ^ n) φ ψ m (C₁ / (3 : ℝ) ^ n) hψ1
      rw [hNr] at h3
      refine h3.trans ?_
      calc (C₁ / (3 : ℝ) ^ n) ^ 2 * (d * V) = C₁ ^ 2 * d * (V / ((3 : ℝ) ^ n) ^ 2) := by
            ring
        _ ≤ C₁ ^ 2 * d * (3 * CP * X) := by gcongr
        _ = _ := by ring
    have hGG : blockMean 0 (3 ^ n) G ⬝ᵥ blockMean 0 (3 ^ n) G ≤ Y :=
      (blockPair_self 0 n G G).symm.le.trans (blockSq_top_le_fluxScaleSum n G)
    have h4 := mul_sqrt_mul_sqrt_le zero_le_one hK1 hFF hGG
    simpa only [one_mul] using h4
  -- the unit-scale term
  have hU := hu n φ ψ m G hψ1 hψ2
  have hVe : (((3 : ℝ) ^ n) ^ d)⁻¹ * ∑ x ∈ latticeCube (0 : Site d) (3 ^ n),
      (φ x - m) ^ 2 / ((3 : ℝ) ^ n) ^ 4 = V / ((3 : ℝ) ^ n) ^ 4 := by
    rw [← Finset.sum_div, ← mul_div_assoc]
  rw [hVe] at hU
  have hU' := hU.trans (unit_term_le_mul_sqrt_mul_sqrt_of_div_le hAu hCP hN1 hT0 hV0
    (cubeAvg_nonneg _ _ _ fun e => sq_nonneg _) hTX hVP (cubeAvg_sq_div_le_fluxScaleSum n G))
  -- the intermediate scales
  have hS := hsum n (fun k => blockOsc 0 n k F) (fun k => blockSq 0 n k G)
    (fun j => blockSq 0 n j (fun e => φ e.tgt - φ e.src))
    (cubeAvg 0 (3 ^ n) (fun e => (φ e.tgt - φ e.src) ^ 2)) V
    (fun k => blockOsc_nonneg _ _ _ _) (fun k => blockSq_nonneg _ _ _ _) hs0 hT0 hV0
    (fun k hk => ha n k hk φ ψ m hψ1 hψ2)
  have hS' := hS.trans (mul_sqrt_mul_sqrt_le hCs hK2 (X := X) (by
    show X + V / ((3 : ℝ) ^ n) ^ 2 ≤ (1 + 3 * CP) * X
    linarith) (sum_blockSq_div_le_fluxScaleSum n G))
  refine (le_of_eq_neg_of_abs_sub_le (cubeAvg_cutoff_energy_eq c (3 ^ n) φ ψ m hφ hψ)
    (abs_cubeAvg_mul_sub_le 0 n F G) hB hU' hS').trans (le_of_eq ?_)
  ring

end LatticeHC

end
