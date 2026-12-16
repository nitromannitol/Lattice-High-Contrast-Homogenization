import LatticeHC.Support.TwoScale.BracketPointwise
import LatticeHC.Support.TwoScale.EnergyPointwise

/-!
# The energy of the solution minus the trial function, pointwise

The deterministic half of Step 4 of the proof of `e:general-dirichlet` and `e:general-bracket`.
For a fixed conductance, a trial function `φ` glued from tile optimizers of slopes `ξ_y`, and a
solution `u_L` of `L² L_c u_L = mF` in the box, the energy `Z = ℰ_L(u_L − φ)` is at most
`G = 2Q + 4(K₁² + d²K₂²) W` with `Q` the bracket and `W = L^{−d} Σ_e w_e c_e`. The ingredients are
the bound `ℰ_L(φ) ≤ 2(K₁² + d²K₂²) W` (tile by tile through the optimizer property, and on the strip
through the gradient of `ū`) and the identification of `ℰ_L(u_L)` with `Q`. No probability measure
enters; the second moment of `G` is taken in `EnergySecondMoment`.
-/

open LatticeProb

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- **The tile term**: if `Σ w c g² ≤ Σ w c ξ²` with `ξ² ≤ a²` and `δ² ≤ b²`, then
`Σ w c (g + δ)² ≤ 2 (a² + b²) Σ w c` (the square of a sum is at most twice the sum of squares). -/
private theorem sum_mul_sq_add_le_of_sum_sq_le {ι : Type*} (s : Finset ι) (w c g δ ξ : ι → ℝ)
    (a b : ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (hc : ∀ i ∈ s, 0 ≤ c i)
    (hg : ∑ i ∈ s, w i * (c i * g i ^ 2) ≤ ∑ i ∈ s, w i * (c i * ξ i ^ 2))
    (hξ : ∀ i ∈ s, ξ i ^ 2 ≤ a ^ 2) (hδ : ∀ i ∈ s, δ i ^ 2 ≤ b ^ 2) :
    ∑ i ∈ s, w i * (c i * (g i + δ i) ^ 2) ≤ 2 * (a ^ 2 + b ^ 2) * ∑ i ∈ s, w i * c i := by
  have h1 : ∑ i ∈ s, w i * (c i * (g i + δ i) ^ 2) ≤
      2 * ∑ i ∈ s, w i * (c i * g i ^ 2) + 2 * ∑ i ∈ s, w i * (c i * δ i ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    have := mul_nonneg (hw i hi) (hc i hi)
    nlinarith [mul_nonneg this (sq_nonneg (g i - δ i))]
  have h2 : ∑ i ∈ s, w i * (c i * ξ i ^ 2) ≤ a ^ 2 * ∑ i ∈ s, w i * c i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have := mul_nonneg (hw i hi) (hc i hi)
    nlinarith [mul_le_mul_of_nonneg_left (hξ i hi) this]
  have h3 : ∑ i ∈ s, w i * (c i * δ i ^ 2) ≤ b ^ 2 * ∑ i ∈ s, w i * c i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have := mul_nonneg (hw i hi) (hc i hi)
    nlinarith [mul_le_mul_of_nonneg_left (hδ i hi) this]
  linarith

/-- **The face-weighted energy sum of the optimizer on a tile** is at most that of its affine
boundary data: `Σ_{e ⊂ □} w c (∇u_D)² ≤ Σ_{e ⊂ □} w c p_{j(e)}²`. -/
private theorem sum_faceWeight_mul_sq_grad_le_sum_slope {c : Edge d → ℝ} (hc : ∀ e, 0 < c e)
    {z : Site d} {r : ℕ} (hr : 1 ≤ r) {p q : Fin d → ℝ} {uN uD : Site d → ℝ}
    (hpair : IsOptimizerPair c z r (fun e _ => hc e) p q uN uD) :
    ∑ e ∈ edgesOf z r, faceWeight z r e * (c e * (uD e.tgt - uD e.src) ^ 2) ≤
      ∑ e ∈ edgesOf z r, faceWeight z r e * (c e * p e.2 ^ 2) := by
  have h := hpair.cubeEnergy_le_affine
  unfold cubeEnergy at h
  have hr0 : 0 < ((r : ℝ) ^ d)⁻¹ := by
    have : (0 : ℝ) < r := by exact_mod_cast hr
    positivity
  have h' := le_of_mul_le_mul_left h hr0
  simp only [affine_tgt_sub_src] at h'
  simpa only [mul_assoc] using h'

/-- On a tile, the slope `ξ_y` is bounded by `K₁ / L`: `ξ_{y,j}` is the gradient of `ū` along the
edge of the cube from the corner of the tile in direction `j`. -/
private theorem abs_tileSlope_le {L r : ℕ} (hr : 1 ≤ r) (ū : Site d → ℝ) (K₁ : ℝ)
    (hK₁ : ∀ e ∈ edgesOf (0 : Site d) L, |ū e.tgt - ū e.src| ≤ K₁ / L)
    {y : Fin d → ℕ} (hy : y ∈ tileIndex d L r) (j : Fin d) :
    |tileSlope ū r y j| ≤ K₁ / L := by
  have hsub := latticeCube_tile_subset hy
  have h1 : tileCorner r y ∈ latticeCube (tileCorner r y) r :=
    (mem_latticeCube_iff_coord _ _ _).2 fun i => ⟨le_rfl, by simp⟩
  have h2 : tileCorner r y + unit j ∈ latticeCube (tileCorner r y) r := by
    refine (mem_latticeCube_iff_coord _ _ _).2 fun i => ⟨?_, ?_⟩
    · simp only [Pi.add_apply, unit, Pi.single_apply]
      split_ifs <;> omega
    · simp only [Pi.add_apply, unit, Pi.single_apply]
      split_ifs <;> omega
  exact hK₁ (tileCorner r y, j) (mem_edgesOf_iff_endpoints_mem.2 ⟨hsub h1, hsub h2⟩)

/-- **The face-weighted energy of the trial function is controlled by the face-weighted conductance
sum**: `Σ_e w_e c_e (∇φ)² ≤ 2 (K₁² + d² K₂²) L⁻² Σ_e w_e c_e`. On a tile, `∇φ = ∇u_D + δ` with
`Σ w c (∇u_D)² ≤ Σ w c ξ²`, `|ξ| ≤ K₁/L` and `|δ| ≤ d r K₂/L² ≤ d K₂/L`; on the strip where
`ρ_e > 0`, `∇φ = ∇ū`. -/
private theorem sum_faceWeight_mul_sq_trial_grad_le (c : Edge d → ℝ) (hc : ∀ e, 0 < c e)
    (D : ℝ) (L r : ℕ) (hr : 1 ≤ r) (hrL : r ≤ L) (ū : Site d → ℝ) (K₁ K₂ : ℝ) (hK₂ : 0 ≤ K₂)
    (hK₁ : ∀ e ∈ edgesOf (0 : Site d) L, |ū e.tgt - ū e.src| ≤ K₁ / L)
    (hK₂' : ∀ (x : Site d) (i j : Fin d), x ∈ latticeCube (0 : Site d) L →
      x + unit i ∈ latticeCube (0 : Site d) L → x + unit j ∈ latticeCube (0 : Site d) L →
      x + unit i + unit j ∈ latticeCube (0 : Site d) L →
      |ū (x + unit i + unit j) - ū (x + unit i) - ū (x + unit j) + ū x| ≤ K₂ / (L : ℝ) ^ 2)
    (uN uD : (Fin d → ℕ) → Site d → ℝ)
    (hpair : ∀ y, IsOptimizerPair c (tileCorner r y) r (fun e _ => hc e) (tileSlope ū r y)
      (D • tileSlope ū r y) (uN y) (uD y)) :
    ∑ e ∈ edgesOf (0 : Site d) L, faceWeight 0 L e * (c e *
        (trialFunction L r ū uD e.tgt - trialFunction L r ū uD e.src) ^ 2) ≤
      2 * (K₁ ^ 2 + (d : ℝ) ^ 2 * K₂ ^ 2) / (L : ℝ) ^ 2 *
        ∑ e ∈ edgesOf (0 : Site d) L, faceWeight 0 L e * c e := by
  classical
  have hL : (0 : ℝ) < L := by
    have : 0 < L := by omega
    exact_mod_cast this
  have hb : ∀ y ∈ tileIndex d L r, ∀ x ∈ vertexBoundary (tileCorner r y) r,
      uD y x = affine (tileSlope ū r y) x := fun y _ => (hpair y).2.2.1
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Edge d → ℝ, ∀ e, ρ e = faceWeight (0 : Site d) L e -
      ∑ y ∈ tileIndex d L r,
        (if e ∈ edgesOf (tileCorner r y) r then faceWeight (tileCorner r y) r e else 0) :=
    ⟨_, fun e => rfl⟩
  have hρ0 : ∀ e, 0 ≤ ρ e := fun e => by
    rw [hρ]
    exact sub_nonneg.2 (sum_tile_faceWeight_le L r e)
  have hS1 := sum_faceWeight_mul_eq_sum_tile_add_strip L r (fun e => c e *
    (trialFunction L r ū uD e.tgt - trialFunction L r ū uD e.src) ^ 2)
  have hS2 := sum_faceWeight_mul_eq_sum_tile_add_strip L r c
  beta_reduce at hS1 hS2
  simp only [← hρ] at hS1 hS2
  have hKc : (K₁ / L) ^ 2 ≤ 2 * (K₁ ^ 2 + (d : ℝ) ^ 2 * K₂ ^ 2) / (L : ℝ) ^ 2 := by
    rw [div_pow]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg K₁, sq_nonneg ((d : ℝ) * K₂)])
      (sq_nonneg _)
  have htile : ∀ y ∈ tileIndex d L r,
      ∑ e ∈ edgesOf (tileCorner r y) r, faceWeight (tileCorner r y) r e * (c e *
          (trialFunction L r ū uD e.tgt - trialFunction L r ū uD e.src) ^ 2) ≤
        2 * (K₁ ^ 2 + (d : ℝ) ^ 2 * K₂ ^ 2) / (L : ℝ) ^ 2 *
          ∑ e ∈ edgesOf (tileCorner r y) r, faceWeight (tileCorner r y) r e * c e := by
    intro y hy
    have hξ : ∀ e ∈ edgesOf (tileCorner r y) r, tileSlope ū r y e.2 ^ 2 ≤ (K₁ / L) ^ 2 :=
      fun e _ => by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_tileSlope_le hr ū K₁ hK₁ hy e.2) 2
    have hδ : ∀ e ∈ edgesOf (tileCorner r y) r,
        ((ū e.tgt - ū e.src) - tileSlope ū r y e.2) ^ 2 ≤ ((d : ℝ) * K₂ / L) ^ 2 := by
      intro e he
      have h1 := abs_grad_sub_tileSlope_le L r ū (K₂ / (L : ℝ) ^ 2) (by positivity) hK₂' y hy e he
      have h2 : (d : ℝ) * r * (K₂ / (L : ℝ) ^ 2) ≤ (d : ℝ) * K₂ / L := by
        have : (d : ℝ) * K₂ / L - (d : ℝ) * r * (K₂ / (L : ℝ) ^ 2) =
            (d : ℝ) * K₂ * ((L : ℝ) - r) / (L : ℝ) ^ 2 := by
          field_simp
        have h3 : 0 ≤ (d : ℝ) * K₂ * ((L : ℝ) - r) / (L : ℝ) ^ 2 :=
          div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg d) hK₂)
            (sub_nonneg.2 (Nat.cast_le.2 hrL))) (sq_nonneg _)
        linarith
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h1.trans h2) 2
    have hg := sum_faceWeight_mul_sq_grad_le_sum_slope hc hr (hpair y)
    have key := sum_mul_sq_add_le_of_sum_sq_le (edgesOf (tileCorner r y) r)
      (fun e => faceWeight (tileCorner r y) r e) c (fun e => uD y e.tgt - uD y e.src)
      (fun e => (ū e.tgt - ū e.src) - tileSlope ū r y e.2) (fun e => tileSlope ū r y e.2)
      (K₁ / L) ((d : ℝ) * K₂ / L) (fun e _ => faceWeight_nonneg _ _ _) (fun e _ => (hc e).le)
      hg hξ hδ
    calc _ = ∑ e ∈ edgesOf (tileCorner r y) r, faceWeight (tileCorner r y) r e * (c e *
          ((uD y e.tgt - uD y e.src) + ((ū e.tgt - ū e.src) - tileSlope ū r y e.2)) ^ 2) := by
          refine Finset.sum_congr rfl fun e he => ?_
          rw [trialFunction_grad_eq_of_mem_tile L r ū uD hb hy he]
          ring
      _ ≤ _ := key
      _ = _ := by
          congr 1
          ring
  have hstrip : ∑ e ∈ edgesOf (0 : Site d) L, ρ e * (c e *
        (trialFunction L r ū uD e.tgt - trialFunction L r ū uD e.src) ^ 2) ≤
      2 * (K₁ ^ 2 + (d : ℝ) ^ 2 * K₂ ^ 2) / (L : ℝ) ^ 2 *
        ∑ e ∈ edgesOf (0 : Site d) L, ρ e * c e := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun e he => ?_
    rcases (hρ0 e).eq_or_lt with h | h
    · rw [← h, zero_mul, zero_mul, mul_zero]
    · rw [trialFunction_grad_eq_of_pos_strip L r ū uD hb (by rw [← hρ]; exact h)]
      have hq : (ū e.tgt - ū e.src) ^ 2 ≤ 2 * (K₁ ^ 2 + (d : ℝ) ^ 2 * K₂ ^ 2) / (L : ℝ) ^ 2 := by
        rw [← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) (hK₁ e he) 2).trans hKc
      have hrc : 0 ≤ ρ e * c e := mul_nonneg h.le (hc e).le
      nlinarith [mul_le_mul_of_nonneg_left hq hrc]
  rw [hS1, hS2, mul_add, Finset.mul_sum]
  exact add_le_add (Finset.sum_le_sum htile) hstrip

/-- **The energy of `u_L − φ`, pointwise** (first conjunct of
`exists_lintegral_sq_solution_trial_energy_le`): for the solution `u_L` of `L² L_c u_L = mF` in the
box and the trial function `φ`, `ℰ_L(u_L − φ) ≤ 2ℰ_L(u_L) + 2ℰ_L(φ)`, with `ℰ_L(u_L) = Q =
L^{−(d+2)} (mF)ᵀ g_{U_L} (mF)` and `ℰ_L(φ) ≤ 2 (K₁² + d² K₂²) W`. -/
theorem energy_sub_trial_le_pointwise (hd : 3 ≤ d) (c : Edge d → ℝ) (hc : ∀ e, 0 < c e)
    (m F : Site d → ℝ) (D : ℝ) (L r : ℕ) (hr : 1 ≤ r) (hrL : r ≤ L) (ū : Site d → ℝ)
    (K₁ K₂ : ℝ) (hK₂ : 0 ≤ K₂)
    (hK₁ : ∀ e ∈ edgesOf (0 : Site d) L, |ū e.tgt - ū e.src| ≤ K₁ / L)
    (hK₂' : ∀ (x : Site d) (i j : Fin d), x ∈ latticeCube (0 : Site d) L →
      x + unit i ∈ latticeCube (0 : Site d) L → x + unit j ∈ latticeCube (0 : Site d) L →
      x + unit i + unit j ∈ latticeCube (0 : Site d) L →
      |ū (x + unit i + unit j) - ū (x + unit i) - ū (x + unit j) + ū x| ≤ K₂ / (L : ℝ) ^ 2)
    (hū0 : ∀ x, x ∉ openBox d L → ū x = 0) (uN uD : (Fin d → ℕ) → Site d → ℝ)
    (hpair : ∀ y, IsOptimizerPair c (tileCorner r y) r (fun e _ => hc e) (tileSlope ū r y)
      (D • tileSlope ū r y) (uN y) (uD y))
    (uL : Site d → ℝ) (huL0 : ∀ x, x ∉ openBox d L → uL x = 0)
    (huL : ∀ x ∈ openBox d L, (L : ℝ) ^ 2 * condLaplacian c uL x = m x * F x) :
    (L : ℝ) ^ 2 * (((L : ℝ) ^ d)⁻¹ * ∑ x ∈ latticeCube (0 : Site d) L, ∑ j : Fin d,
        c (x, j) * ((uL (x + unit j) - trialFunction L r ū uD (x + unit j)) -
          (uL x - trialFunction L r ū uD x)) ^ 2) ≤
      2 * ((L : ℝ) ^ (-((d : ℝ) + 2)) * ∑ x ∈ openBox d L, ∑ z ∈ openBox d L,
        m x * F x * dirichletGreen c (openBox d L) x z * (m z * F z)) +
      4 * (K₁ ^ 2 + (d : ℝ) ^ 2 * K₂ ^ 2) *
        (((L : ℝ) ^ d)⁻¹ * ∑ e ∈ edgesOf (0 : Site d) L, faceWeight 0 L e * c e) := by
  have hL0 : (0 : ℝ) < L := by
    have : 0 < L := by omega
    exact_mod_cast this
  have hLd : (0 : ℝ) < (L : ℝ) ^ d := pow_pos hL0 d
  have hφ0 : ∀ x, x ∉ openBox d L → trialFunction L r ū uD x = 0 := fun x hx =>
    trialFunction_eq_zero_of_not_mem_openBox L r c hc D ū uN uD hpair hū0 hx
  have hu : ∀ x, uL x = ((L : ℝ) ^ 2)⁻¹ *
      ∑ z ∈ openBox d L, dirichletGreen c (openBox d L) x z * (m z * F z) :=
    eq_inv_mul_dirichletGreen_of_mul_condLaplacian (by omega) c hc (openBox d L) uL
      (fun x => m x * F x) (pow_pos hL0 2).ne' huL0 huL
  -- the energy of `u_L` is the bracket
  have hprim := scaled_quadratic_form_eq_primal (by omega) c hc L (by omega)
    (fun x => m x * F x) (fun _ => 0) (fun _ _ => rfl)
  have hEu : (L : ℝ) ^ 2 * (((L : ℝ) ^ d)⁻¹ * ∑ x ∈ latticeCube (0 : Site d) L, ∑ j : Fin d,
        c (x, j) * (uL (x + unit j) - uL x) ^ 2) =
      ((L : ℝ) ^ (d + 2))⁻¹ * ∑ x ∈ openBox d L, (m x * F x) *
        ∑ z ∈ openBox d L, dirichletGreen c (openBox d L) x z * (m z * F z) := by
    rw [hprim]
    simp only [hu, mul_zero, sub_zero, Finset.sum_const_zero, sub_self, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
  -- the energy of `φ`
  have hcube := cubeAvg_sq_gradient_eq_sum_latticeCube c L (trialFunction L r ū uD) hφ0
  have hgrad := sum_faceWeight_mul_sq_trial_grad_le c hc D L r hr hrL ū K₁ K₂ hK₂ hK₁ hK₂' uN uD
    hpair
  have hEφ : (L : ℝ) ^ 2 * (((L : ℝ) ^ d)⁻¹ * ∑ x ∈ latticeCube (0 : Site d) L, ∑ j : Fin d,
        c (x, j) * (trialFunction L r ū uD (x + unit j) - trialFunction L r ū uD x) ^ 2) ≤
      2 * (K₁ ^ 2 + (d : ℝ) ^ 2 * K₂ ^ 2) *
        (((L : ℝ) ^ d)⁻¹ * ∑ e ∈ edgesOf (0 : Site d) L, faceWeight 0 L e * c e) := by
    rw [← hcube, cubeAvg]
    calc _ ≤ (L : ℝ) ^ 2 * (((L : ℝ) ^ d)⁻¹ * (2 * (K₁ ^ 2 + (d : ℝ) ^ 2 * K₂ ^ 2) /
          (L : ℝ) ^ 2 * ∑ e ∈ edgesOf (0 : Site d) L, faceWeight 0 L e * c e)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgrad (by positivity))
            (by positivity)
      _ = _ := by
          field_simp
  -- the pointwise splitting
  have hsum : ∑ x ∈ latticeCube (0 : Site d) L, ∑ j : Fin d,
      c (x, j) * ((uL (x + unit j) - trialFunction L r ū uD (x + unit j)) -
        (uL x - trialFunction L r ū uD x)) ^ 2 ≤
      2 * ∑ x ∈ latticeCube (0 : Site d) L, ∑ j : Fin d,
        c (x, j) * (uL (x + unit j) - uL x) ^ 2 +
      2 * ∑ x ∈ latticeCube (0 : Site d) L, ∑ j : Fin d,
        c (x, j) * (trialFunction L r ū uD (x + unit j) - trialFunction L r ū uD x) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have := (hc (x, j)).le
    nlinarith [mul_nonneg this (sq_nonneg ((uL (x + unit j) - uL x) +
      (trialFunction L r ū uD (x + unit j) - trialFunction L r ū uD x)))]
  rw [Real.rpow_neg hL0.le, show (d : ℝ) + 2 = ((d + 2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    sum_sum_mul_dirichletGreen_mul_eq c L m F]
  calc _ ≤ (L : ℝ) ^ 2 * (((L : ℝ) ^ d)⁻¹ * (2 * ∑ x ∈ latticeCube (0 : Site d) L, ∑ j : Fin d,
        c (x, j) * (uL (x + unit j) - uL x) ^ 2 +
      2 * ∑ x ∈ latticeCube (0 : Site d) L, ∑ j : Fin d,
        c (x, j) * (trialFunction L r ū uD (x + unit j) - trialFunction L r ū uD x) ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (by positivity)) (by positivity)
    _ = 2 * ((L : ℝ) ^ 2 * (((L : ℝ) ^ d)⁻¹ * ∑ x ∈ latticeCube (0 : Site d) L, ∑ j : Fin d,
        c (x, j) * (uL (x + unit j) - uL x) ^ 2)) +
      2 * ((L : ℝ) ^ 2 * (((L : ℝ) ^ d)⁻¹ * ∑ x ∈ latticeCube (0 : Site d) L, ∑ j : Fin d,
        c (x, j) * (trialFunction L r ū uD (x + unit j) - trialFunction L r ū uD x) ^ 2)) := by
        ring
    _ ≤ _ := by
        rw [hEu]
        linarith

end LatticeHC

end
