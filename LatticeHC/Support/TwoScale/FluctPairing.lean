import LatticeHC.Support.TwoScale.BoxPairSum

/-!
# The fluctuation pairing

Step 3 of the proof of `e:general-dirichlet` and `e:general-bracket`: under the second bound of
(H3), `E|L^{−d} Σ_{x ∈ box} (m_x − 1) G_x| ≤ C M B/√L` for every deterministic `G` with `|G| ≤ B`,
since the kernel form of `L^{−d} G` is at most `C B² L^{2−d}`.
-/

open LatticeProb MeasureTheory

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- For `d ≥ 3` and `L ≥ 1`, the sum of `(1 + |z|)^(2 − d)` over the box `{|z|_∞ ≤ L}` is at most
`(1 + 4 d 3^(d-1)) L²`: for the exponent `s = 2 − d` each shell of
`sum_boxFinset_rpow_le_of_shell` has weight `(1 + k)^1 ≤ 2 L`, so the bound `B` is `2 L`. -/
theorem sum_boxFinset_rpow_two_sub_le (hd : 3 ≤ d) {L : ℕ} (hL : 1 ≤ L) :
    ∑ z ∈ boxFinset (0 : Site d) L, (1 + euclidNorm z) ^ (2 - (d : ℝ)) ≤
      (1 + 4 * (d : ℝ) * 3 ^ (d - 1)) * (L : ℝ) ^ 2 := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL2 : (1 : ℝ) ≤ (L : ℝ) ^ 2 := one_le_pow₀ hL'
  have hB : ∀ k ∈ Finset.Icc 1 L, (1 + (k : ℝ)) ^ ((d : ℝ) - 1 + (2 - (d : ℝ))) ≤ 2 * L := by
    intro k hk
    have hkL : (k : ℝ) ≤ L := by exact_mod_cast (Finset.mem_Icc.mp hk).2
    have hexp : (d : ℝ) - 1 + (2 - (d : ℝ)) = 1 := by ring
    rw [hexp, Real.rpow_one]
    linarith
  have h := sum_boxFinset_rpow_le_of_shell (d := d) (by omega) (by linarith) hB
  linarith

/-- **A lattice pair sum on the box**: for `d ≥ 3`,
`Σ_{x, y ∈ {1, …, L−1}^d} (1 + |x − y|)^{2−d} ≤ (1 + 4 d 3^(d-1)) L^{d+2}`: for fixed `x` the sum
over `y` is at most the sum over the box `{|z|_∞ ≤ L}`, which is at most `C L²`
(`sum_boxFinset_rpow_two_sub_le`), and there are at most `L^d` sites `x`
(`sum_openBox_pair_rpow_le_pow_mul`). -/
theorem sum_openBox_pair_rpow_two_sub_le (hd : 3 ≤ d) (L : ℕ) :
    ∑ x ∈ openBox d L, ∑ y ∈ openBox d L, (1 + euclidNorm (x - y)) ^ (2 - (d : ℝ)) ≤
      (1 + 4 * (d : ℝ) * 3 ^ (d - 1)) * (L : ℝ) ^ (d + 2) := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp [openBox_zero (by omega : 1 ≤ d)]
  · calc ∑ x ∈ openBox d L, ∑ y ∈ openBox d L, (1 + euclidNorm (x - y)) ^ (2 - (d : ℝ))
        ≤ (L : ℝ) ^ d * ((1 + 4 * (d : ℝ) * 3 ^ (d - 1)) * (L : ℝ) ^ 2) :=
          sum_openBox_pair_rpow_le_pow_mul _ (sum_boxFinset_rpow_two_sub_le hd hL)
      _ = (1 + 4 * (d : ℝ) * 3 ^ (d - 1)) * (L : ℝ) ^ (d + 2) := by ring

/-- **The fluctuation pairing** (Step 3 of the proof of
`e:general-dirichlet` and `e:general-bracket`): there is `C(d)` such that, if the weights satisfy
the second bound of (H3) with constant `M`, then for every deterministic `G` with `|G| ≤ B`,
`E |L^{−d} Σ_{x ∈ openBox d L} (m_x − 1) G_x| ≤ C M B / √L`: (H3) applied to `a = L^{−d} G` on the
box, `kernelForm ≤ L^{−2d} B² Σ_{x,y ∈ box} (1 + |x − y|)^{2−d} ≤ C B² L^{2−d}` (the pair sum grows
like `L^{d+2}`), `L^{2−d} ≤ L^{−1}` for `d ≥ 3`, and `E|X| ≤ ‖X‖₄`. -/
theorem exists_lintegral_abs_fluct_pairing_le (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (m : Ω → Site d → ℝ), (∀ x, Measurable fun ω => m ω x) → ∀ M : ℝ, 0 ≤ M →
      (∀ (U : Finset (Site d)) (a : Site d → ℝ), (∀ x, x ∉ U → a x = 0) →
        eLpNorm (fun ω => ∑ x ∈ U, a x * (m ω x - 1)) 4 μ ≤
          ENNReal.ofReal (M * Real.sqrt (kernelForm U a))) →
      ∀ (L : ℕ) (G : Site d → ℝ) (B : ℝ), 0 ≤ B → (∀ x, |G x| ≤ B) →
      ∫⁻ ω, ENNReal.ofReal |((L : ℝ) ^ d)⁻¹ * ∑ x ∈ openBox d L, (m ω x - 1) * G x| ∂μ ≤
        ENNReal.ofReal (C * M * B / Real.sqrt L) := by
  obtain ⟨C₀, hC₀⟩ : ∃ C₀ : ℝ, C₀ = 1 + 4 * (d : ℝ) * 3 ^ (d - 1) := ⟨_, rfl⟩
  have hC₀nn : 0 ≤ C₀ := by rw [hC₀]; positivity
  refine ⟨Real.sqrt C₀, Real.sqrt_nonneg _, ?_⟩
  intro Ω _ μ _ m hm M hM hH3 L G B hB hG
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp [openBox_zero (by omega : 1 ≤ d)]
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  set U : Finset (Site d) := openBox d L with hU
  set a : Site d → ℝ := fun x => if x ∈ U then ((L : ℝ) ^ d)⁻¹ * G x else 0 with ha
  have ha0 : ∀ x, x ∉ U → a x = 0 := fun x hx => by simp [ha, hx]
  have ha1 : ∀ x ∈ U, a x = ((L : ℝ) ^ d)⁻¹ * G x := fun x hx => if_pos hx
  have hXeq : ∀ ω, ∑ x ∈ U, a x * (m ω x - 1) =
      ((L : ℝ) ^ d)⁻¹ * ∑ x ∈ openBox d L, (m ω x - 1) * G x := by
    intro ω
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [ha1 x hx]
    ring
  have hLd : (0 : ℝ) < (L : ℝ) ^ d := pow_pos hL0 d
  have habs : ∀ x y, |a x * a y| ≤ (((L : ℝ) ^ d)⁻¹) ^ 2 * B ^ 2 := by
    intro x y
    have hax : |a x| ≤ ((L : ℝ) ^ d)⁻¹ * B := by
      by_cases hx : x ∈ U
      · rw [ha1 x hx, abs_mul, abs_of_pos (inv_pos.2 hLd)]
        exact mul_le_mul_of_nonneg_left (hG x) (inv_nonneg.2 hLd.le)
      · rw [ha0 x hx, abs_zero]
        positivity
    have hay : |a y| ≤ ((L : ℝ) ^ d)⁻¹ * B := by
      by_cases hy : y ∈ U
      · rw [ha1 y hy, abs_mul, abs_of_pos (inv_pos.2 hLd)]
        exact mul_le_mul_of_nonneg_left (hG y) (inv_nonneg.2 hLd.le)
      · rw [ha0 y hy, abs_zero]
        positivity
    rw [abs_mul]
    calc |a x| * |a y| ≤ (((L : ℝ) ^ d)⁻¹ * B) * (((L : ℝ) ^ d)⁻¹ * B) :=
          mul_le_mul hax hay (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hK : kernelForm U a ≤ C₀ * B ^ 2 / L := by
    have hKnn : ∀ x y : Site d, 0 ≤ (1 + euclidNorm (x - y)) ^ (2 - (d : ℝ)) := fun x y =>
      Real.rpow_nonneg (by linarith [euclidNorm_nonneg (x - y)]) _
    have hpair := sum_openBox_pair_rpow_two_sub_le hd L
    have hpow : (((L : ℝ) ^ d)⁻¹) ^ 2 * (L : ℝ) ^ (d + 2) ≤ (L : ℝ)⁻¹ := by
      have h1 : (L : ℝ) ^ (d + 2) * L ≤ ((L : ℝ) ^ d) ^ 2 := by
        rw [← pow_succ, ← pow_mul]
        exact pow_le_pow_right₀ hLr (by omega)
      rw [inv_pow, inv_mul_le_iff₀ (by positivity), ← div_eq_mul_inv, le_div_iff₀ hL0]
      exact h1
    calc kernelForm U a
        ≤ ∑ x ∈ U, ∑ y ∈ U, (((L : ℝ) ^ d)⁻¹) ^ 2 * B ^ 2 *
            (1 + euclidNorm (x - y)) ^ (2 - (d : ℝ)) := by
          unfold kernelForm
          exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
            mul_le_mul_of_nonneg_right (habs x y) (hKnn x y)
      _ = (((L : ℝ) ^ d)⁻¹) ^ 2 * B ^ 2 * ∑ x ∈ U, ∑ y ∈ U,
            (1 + euclidNorm (x - y)) ^ (2 - (d : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
      _ ≤ (((L : ℝ) ^ d)⁻¹) ^ 2 * B ^ 2 * (C₀ * (L : ℝ) ^ (d + 2)) := by
          rw [hC₀]
          gcongr
      _ = C₀ * B ^ 2 * ((((L : ℝ) ^ d)⁻¹) ^ 2 * (L : ℝ) ^ (d + 2)) := by ring
      _ ≤ C₀ * B ^ 2 * (L : ℝ)⁻¹ := by gcongr
      _ = C₀ * B ^ 2 / L := by rw [div_eq_mul_inv]
  have hmeas : Measurable fun ω => ∑ x ∈ U, a x * (m ω x - 1) :=
    Finset.measurable_sum _ fun x _ => measurable_const.mul ((hm x).sub_const 1)
  have h4 := hH3 U a ha0
  have hint : ∫⁻ ω, ENNReal.ofReal |((L : ℝ) ^ d)⁻¹ * ∑ x ∈ openBox d L, (m ω x - 1) * G x| ∂μ =
      eLpNorm (fun ω => ∑ x ∈ U, a x * (m ω x - 1)) 1 μ := by
    rw [eLpNorm_one_eq_lintegral_enorm]
    refine lintegral_congr fun ω => ?_
    rw [hXeq ω, Real.enorm_eq_ofReal_abs]
  rw [hint]
  calc eLpNorm (fun ω => ∑ x ∈ U, a x * (m ω x - 1)) 1 μ
      ≤ eLpNorm (fun ω => ∑ x ∈ U, a x * (m ω x - 1)) 4 μ :=
        eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) hmeas.aestronglyMeasurable
    _ ≤ ENNReal.ofReal (M * Real.sqrt (kernelForm U a)) := h4
    _ ≤ ENNReal.ofReal (M * Real.sqrt (C₀ * B ^ 2 / L)) :=
        ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hK) hM)
    _ = ENNReal.ofReal (Real.sqrt C₀ * M * B / Real.sqrt L) := by
        congr 1
        rw [Real.sqrt_div' _ hL0.le, Real.sqrt_mul hC₀nn, Real.sqrt_sq hB]
        ring

end LatticeHC

end
