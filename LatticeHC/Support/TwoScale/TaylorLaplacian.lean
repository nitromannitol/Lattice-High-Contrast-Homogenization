import LatticeHC.Support.TwoScale.SineCoeff

/-!
# The discrete Laplacian of a smooth function

For `u ∈ C⁴(ℝ^d)` with fourth coordinate derivatives bounded by `K`, `|Σ_i (2u(z) − u(z + h e_i) −
u(z − h e_i)) + h² Δu(z)| ≤ d K h⁴/12`, by Taylor's formula with Lagrange remainder along each
coordinate line, the odd terms cancelling.
-/

open LatticeProb

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- The `k`-th derivative of the restriction of a `C^n` function `w` to the line `s ↦ z + s v` is
`iteratedFDeriv ℝ k w (z + t v)` applied to `k` copies of `v`. -/
theorem iteratedDeriv_comp_add_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : E → ℝ} {n : ℕ} (hw : ContDiff ℝ n w) (z v : E) {k : ℕ} (hk : k ≤ n) (t : ℝ) :
    iteratedDeriv k (fun s : ℝ => w (z + s • v)) t =
      iteratedFDeriv ℝ k w (z + t • v) (fun _ => v) := by
  set L : ℝ →L[ℝ] E := ContinuousLinearMap.toSpanSingleton ℝ v with hL
  have hw' : ContDiff ℝ n (fun y => w (z + y)) := hw.comp (contDiff_const.add contDiff_id)
  have h1 : (fun s : ℝ => w (z + s • v)) = (fun y => w (z + y)) ∘ L := by
    funext s; simp [L]
  rw [iteratedDeriv_eq_iteratedFDeriv, h1, L.iteratedFDeriv_comp_right hw' t (by exact_mod_cast hk),
    iteratedFDeriv_comp_add_left]
  simp [L]

/-- Taylor's formula of order three with Lagrange remainder for a real `C⁴` function whose fourth
derivative is bounded by `K`. -/
theorem abs_sub_taylor_three_le {g : ℝ → ℝ} (hg : ContDiff ℝ 4 g) {K : ℝ}
    (hK : ∀ t, |iteratedDeriv 4 g t| ≤ K) (x : ℝ) :
    |g x - (g 0 + x * iteratedDeriv 1 g 0 + x ^ 2 / 2 * iteratedDeriv 2 g 0 +
      x ^ 3 / 6 * iteratedDeriv 3 g 0)| ≤ K * x ^ 4 / 24 := by
  by_cases hx : x = 0
  · subst hx; simp
  have hf : ContDiffOn ℝ ((3 : ℕ) + 1) g (Set.uIcc 0 x) := by
    exact_mod_cast hg.contDiffOn
  obtain ⟨ξ, hξ, h⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (Ne.symm hx) hf
  have hU : UniqueDiffOn ℝ (Set.uIcc 0 x) := uniqueDiffOn_Icc (by grind)
  have hmem : (0 : ℝ) ∈ Set.uIcc 0 x := Set.left_mem_uIcc
  have hD : ∀ k : ℕ, k ≤ 3 → iteratedDerivWithin k g (Set.uIcc 0 x) 0 = iteratedDeriv k g 0 :=
    fun k hk => iteratedDerivWithin_eq_iteratedDeriv hU
      (hg.contDiffAt.of_le (by exact_mod_cast hk.trans (by norm_num))) hmem
  rw [taylor_within_apply] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hD 0 (by norm_num), hD 1 (by norm_num),
    hD 2 (by norm_num), hD 3 (by norm_num)] at h
  norm_num [Nat.factorial] at h
  have h2 : g x - (g 0 + x * iteratedDeriv 1 g 0 + x ^ 2 / 2 * iteratedDeriv 2 g 0 +
      x ^ 3 / 6 * iteratedDeriv 3 g 0) = iteratedDeriv 4 g ξ * x ^ 4 / 24 := by
    rw [iteratedDeriv_one]
    linarith
  rw [h2, abs_div, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ x ^ 4)]
  have := hK ξ
  have hx4 : 0 ≤ x ^ 4 := by positivity
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 24), div_le_div_iff_of_pos_right (by norm_num)]
  nlinarith

/-- The second central difference of a `C⁴` function along a line, with the second derivative
correction, is bounded by `K h⁴ / 12` when the fourth derivative in direction `v` is bounded by
`K`. -/
theorem abs_secondDiff_add_sq_mul_iteratedFDeriv_two_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u : E → ℝ} (hu : ContDiff ℝ 4 u) {K : ℝ} (v : E)
    (hK : ∀ y : E, |iteratedFDeriv ℝ 4 u y ![v, v, v, v]| ≤ K) (z : E) (h : ℝ) :
    |2 * u z - u (z + h • v) - u (z - h • v) + h ^ 2 * iteratedFDeriv ℝ 2 u z ![v, v]| ≤
      K * h ^ 4 / 12 := by
  set g : ℝ → ℝ := fun s => u (z + s • v) with hgdef
  have hg : ContDiff ℝ 4 g := hu.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hder : ∀ k : ℕ, k ≤ 4 → ∀ t : ℝ,
      iteratedDeriv k g t = iteratedFDeriv ℝ k u (z + t • v) (fun _ => v) := fun k hk t =>
    iteratedDeriv_comp_add_smul (n := 4) (by exact_mod_cast hu) z v hk t
  have h4 : ∀ t, |iteratedDeriv 4 g t| ≤ K := fun t => by
    rw [hder 4 le_rfl t]
    have e : (fun _ : Fin 4 => v) = ![v, v, v, v] := by
      funext i; fin_cases i <;> rfl
    rw [e]
    exact hK _
  have h2 : iteratedFDeriv ℝ 2 u z ![v, v] = iteratedDeriv 2 g 0 := by
    rw [hder 2 (by norm_num) 0, zero_smul, add_zero]
    congr 1
    funext i; fin_cases i <;> rfl
  have e1 := abs_sub_taylor_three_le hg h4 h
  have e2 := abs_sub_taylor_three_le hg h4 (-h)
  have hg0 : g 0 = u z := by simp [g]
  have hgh : g h = u (z + h • v) := rfl
  have hgnh : g (-h) = u (z - h • v) := by simp [g, sub_eq_add_neg]
  rw [h2]
  rw [hg0, hgh] at e1
  rw [hg0, hgnh] at e2
  have hp : (-h) ^ 4 = h ^ 4 := by ring
  rw [hp] at e2
  rw [abs_le] at e1 e2 ⊢
  constructor <;> nlinarith [e1.1, e1.2, e2.1, e2.2]

/-- **The discrete Laplacian of a smooth function**: for `u ∈ C⁴(ℝ^d)` whose fourth derivatives
along the coordinate directions are bounded by `K`, `|Σ_i (2u(z) − u(z + h e_i) − u(z − h e_i)) + h²
Δu(z)| ≤ d K h⁴/12` (Taylor's formula with Lagrange remainder of order four along each coordinate
line, the odd terms cancelling). -/
theorem abs_sum_secondDiff_add_sq_mul_laplacianSum_le (u : Euc d → ℝ) (hu : ContDiff ℝ 4 u)
    (K : ℝ)
    (hK : ∀ (y : Euc d) (i : Fin d), |iteratedFDeriv ℝ 4 u y
      ![EuclideanSpace.single i 1, EuclideanSpace.single i 1, EuclideanSpace.single i 1,
        EuclideanSpace.single i 1]| ≤ K)
    (z : Euc d) (h : ℝ) :
    |∑ i, (2 * u z - u (z + h • EuclideanSpace.single i 1) -
        u (z - h • EuclideanSpace.single i 1)) + h ^ 2 * laplacianSum u z| ≤
      d * K * h ^ 4 / 12 := by
  have hlap : laplacianSum u z =
      ∑ i, iteratedFDeriv ℝ 2 u z ![EuclideanSpace.single i 1, EuclideanSpace.single i 1] := rfl
  rw [hlap, Finset.mul_sum, ← Finset.sum_add_distrib]
  calc _ ≤ ∑ i : Fin d, |(2 * u z - u (z + h • EuclideanSpace.single i 1) -
          u (z - h • EuclideanSpace.single i 1)) + h ^ 2 * iteratedFDeriv ℝ 2 u z
            ![EuclideanSpace.single i 1, EuclideanSpace.single i 1]| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin d, K * h ^ 4 / 12 := Finset.sum_le_sum fun i _ => by
        have := abs_secondDiff_add_sq_mul_iteratedFDeriv_two_le hu
          (EuclideanSpace.single i 1) (fun y => hK y i) z h
        rwa [sub_add_eq_add_sub] at this ⊢
    _ = d * K * h ^ 4 / 12 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end LatticeHC

end
