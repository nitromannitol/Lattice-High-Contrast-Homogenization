import LatticeHC.Support.Analysis.LocalCorrector
import LatticeHC.Support.TwoScale.TrialPair

/-!
# The corrector part of the source pairing

Pointwise in the environment (`e:local-corrector`), `|L^{−d} Σ_{x ∈ box} m F (φ − ū)|` is bounded
tile by tile through Cauchy–Schwarz, the local corrector inequality, and
`ℰ_□(u_D − ξ·x) ≤ ℰ_□(ξ·x)`.
-/

open LatticeProb

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- **Energy of the tile term**: for an optimizer pair, `ℰ_□(u_D − p·x) ≤ ℰ_□(p·x)`. The cross term
`ℰ_□(u_D, u_D − p·x)` vanishes by the Euler–Lagrange equation of `u_D`, because `u_D − p·x`
vanishes on the vertex boundary. -/
theorem cubeEnergy_sub_affine_le {c : Edge d → ℝ} (hc : ∀ e, 0 < c e) {z : Site d} {L : ℕ}
    {p q : Fin d → ℝ} {uN uD : Site d → ℝ}
    (hpair : IsOptimizerPair c z L (fun e _ => hc e) p q uN uD) :
    cubeEnergy c z L (fun x => uD x - affine p x) ≤ cubeEnergy c z L (affine p) := by
  exact hpair.cubeEnergy_sub_affine_le

/-- The energy of an affine function with slope `p`, `p_j² ≤ ε`, on a cube is at most `ε` times the
face-weighted mean conductance: `ℰ_□(p·x) ≤ ε L^{−d} Σ_{e ⊂ □} w_□(e) c_e`. -/
theorem cubeEnergy_affine_le_mul_weighted_mean (c : Edge d → ℝ) (hc : ∀ e, 0 < c e)
    (z : Site d) (L : ℕ) (p : Fin d → ℝ) (ε : ℝ) (hp : ∀ j, p j ^ 2 ≤ ε) :
    cubeEnergy c z L (affine p) ≤
      ε * (((L : ℝ) ^ d)⁻¹ * ∑ e ∈ edgesOf z L, faceWeight z L e * c e) := by
  unfold cubeEnergy
  simp only [affine_tgt_sub_src]
  have hL : 0 ≤ ((L : ℝ) ^ d)⁻¹ := by positivity
  calc ((L : ℝ) ^ d)⁻¹ * ∑ e ∈ edgesOf z L, faceWeight z L e * c e * (p e.2) ^ 2
      ≤ ((L : ℝ) ^ d)⁻¹ * ∑ e ∈ edgesOf z L, ε * (faceWeight z L e * c e) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => ?_) hL
        have := mul_nonneg (faceWeight_nonneg z L e) (hc e).le
        nlinarith [hp e.2]
    _ = _ := by rw [← Finset.mul_sum]; ring

/-- **Cauchy–Schwarz on a finite set, normalized**: for `m ≥ 0` and `|F| ≤ B`,
`Σ_S |m F h| ≤ B |S| (avg_S m)^{1/2} (avg_S m h²)^{1/2}`, in `ℝ≥0∞`. -/
theorem ofReal_sum_abs_mul_le_card_mul_avg_rpow (S : Finset (Site d)) (hS : S.card ≠ 0)
    (m h F : Site d → ℝ) (hm : ∀ x, 0 ≤ m x) (B : ℝ) (hB : 0 ≤ B) (hF : ∀ x, |F x| ≤ B) :
    ENNReal.ofReal (∑ x ∈ S, |m x * F x * h x|) ≤
      ENNReal.ofReal B * ((S.card : ENNReal) *
        avg S (fun x => ENNReal.ofReal (m x)) ^ (1 / 2 : ℝ) *
        avg S (fun x => ENNReal.ofReal (m x * h x ^ 2)) ^ (1 / 2 : ℝ)) := by
  have h1 : ∑ x ∈ S, |m x * F x * h x| ≤
      B * (Real.sqrt (∑ x ∈ S, m x) * Real.sqrt (∑ x ∈ S, m x * h x ^ 2)) := by
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt S (fun x => Real.sqrt (m x))
      (fun x => Real.sqrt (m x) * |h x|)
    have e1 : ∀ x, Real.sqrt (m x) * (Real.sqrt (m x) * |h x|) = m x * |h x| := fun x => by
      rw [← mul_assoc, Real.mul_self_sqrt (hm x)]
    have e2 : ∀ x, (Real.sqrt (m x)) ^ 2 = m x := fun x => Real.sq_sqrt (hm x)
    have e3 : ∀ x, (Real.sqrt (m x) * |h x|) ^ 2 = m x * h x ^ 2 := fun x => by
      rw [mul_pow, e2, sq_abs]
    simp only [e1, e2, e3] at hcs
    calc ∑ x ∈ S, |m x * F x * h x| ≤ ∑ x ∈ S, B * (m x * |h x|) := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (hm x)]
          have := mul_nonneg (hm x) (abs_nonneg (h x))
          nlinarith [hF x]
      _ = B * ∑ x ∈ S, m x * |h x| := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hcs hB
  have hA : 0 ≤ ∑ x ∈ S, m x := Finset.sum_nonneg fun x _ => hm x
  have hA' : 0 ≤ ∑ x ∈ S, m x * h x ^ 2 :=
    Finset.sum_nonneg fun x _ => mul_nonneg (hm x) (sq_nonneg _)
  have hcard0 : ((S.card : ENNReal))⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)
  have hcardt : ((S.card : ENNReal))⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (by exact_mod_cast hS)
  have hhalf : ((S.card : ENNReal))⁻¹ ^ (1 / 2 : ℝ) * ((S.card : ENNReal))⁻¹ ^ (1 / 2 : ℝ) =
      ((S.card : ENNReal))⁻¹ := by
    rw [← ENNReal.rpow_add _ _ hcard0 hcardt]
    norm_num
  have hinv : (S.card : ENNReal) * ((S.card : ENNReal))⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (by exact_mod_cast hS) (ENNReal.natCast_ne_top _)
  calc ENNReal.ofReal (∑ x ∈ S, |m x * F x * h x|)
      ≤ ENNReal.ofReal (B * (Real.sqrt (∑ x ∈ S, m x) *
          Real.sqrt (∑ x ∈ S, m x * h x ^ 2))) := ENNReal.ofReal_le_ofReal h1
    _ = ENNReal.ofReal B * ((∑ x ∈ S, ENNReal.ofReal (m x)) ^ (1 / 2 : ℝ) *
          (∑ x ∈ S, ENNReal.ofReal (m x * h x ^ 2)) ^ (1 / 2 : ℝ)) := by
        rw [ENNReal.ofReal_mul hB, ENNReal.ofReal_mul (Real.sqrt_nonneg _),
          ← ENNReal.ofReal_sum_of_nonneg fun x _ => hm x,
          ← ENNReal.ofReal_sum_of_nonneg fun x _ => mul_nonneg (hm x) (sq_nonneg _),
          Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
          ← ENNReal.ofReal_rpow_of_nonneg hA (by norm_num),
          ← ENNReal.ofReal_rpow_of_nonneg hA' (by norm_num)]
    _ = _ := by
        congr 1
        simp only [avg]
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
        generalize (∑ x ∈ S, ENNReal.ofReal (m x)) ^ (1 / 2 : ℝ) = P
        generalize (∑ x ∈ S, ENNReal.ofReal (m x * h x ^ 2)) ^ (1 / 2 : ℝ) = Q
        generalize ((S.card : ENNReal))⁻¹ ^ (1 / 2 : ℝ) = a at hhalf ⊢
        calc P * Q = 1 * (P * Q) := (one_mul _).symm
          _ = ((S.card : ENNReal) * (a * a)) * (P * Q) := by rw [hhalf, hinv]
          _ = _ := by ring

/-- **The corrector part of the source pairing, pointwise** (`e:local-corrector`): there is `C(d)`
such that, for `m ≥ 0`, `|F| ≤ B`, tiles of side `r ≥ 1` and the trial function `φ`,
`|L^{−d} Σ_{x ∈ box} m_x F_x (φ − ū)(x)| ≤ L^{−d} B Σ_y |□_y| (avg_{□_y} m)^{1/2}
(C r² ‖m‖_{2d,□_y} ‖ν‖_{2d,□_y} ℰ_{□_y}(ξ_y·x))^{1/2}`: `φ − ū = Σ_y h_y` with
`h_y = u_D − ξ_y·x` on tile `y` (zero on its vertex boundary, so the tiles do not interact),
Cauchy–Schwarz on each tile, the local corrector inequality, and
`ℰ_{□}(u_D − ξ·x) = ℰ_{□}(ξ·x) − ℰ_{□}(u_D) ≤ ℰ_{□}(ξ·x)` (Euler–Lagrange equation of `u_D`). -/
theorem exists_abs_corrector_source_le (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : Edge d → ℝ) (hc : ∀ e, 0 < c e) (m : Site d → ℝ), (∀ x, 0 ≤ m x) →
      ∀ (D : ℝ) (L r : ℕ), 1 ≤ r → ∀ (ū : Site d → ℝ) (uN uD : (Fin d → ℕ) → Site d → ℝ),
      (∀ y, IsOptimizerPair c (tileCorner r y) r (fun e _ => hc e) (tileSlope ū r y)
        (D • tileSlope ū r y) (uN y) (uD y)) →
      ∀ (F : Site d → ℝ) (B : ℝ), 0 ≤ B → (∀ x, |F x| ≤ B) →
      ENNReal.ofReal |((L : ℝ) ^ d)⁻¹ * ∑ x ∈ openBox d L,
          m x * F x * (trialFunction L r ū uD x - ū x)| ≤
        ENNReal.ofReal (((L : ℝ) ^ d)⁻¹ * B) * ∑ y ∈ tileIndex d L r,
          ((latticeCube (tileCorner r y) r).card : ENNReal) *
            avg (latticeCube (tileCorner r y) r) (fun x => ENNReal.ofReal (m x)) ^ (1 / 2 : ℝ) *
            (ENNReal.ofReal (C * (r : ℝ) ^ 2) *
              localNorm (2 * d) (latticeCube (tileCorner r y) r) (fun x => ENNReal.ofReal (m x)) *
              localNorm (2 * d) (latticeCube (tileCorner r y) r) (nuField c) *
              ENNReal.ofReal (cubeEnergy c (tileCorner r y) r (affine (tileSlope ū r y)))) ^
              (1 / 2 : ℝ) := by
  obtain ⟨C, hC0, hC⟩ := local_corrector hd
  refine ⟨C, hC0, ?_⟩
  intro c hc m hm D L r hr ū uN uD hpair F B hB hF
  have hcard : ∀ y : Fin d → ℕ, (latticeCube (tileCorner r y) r).card ≠ 0 := fun y => by
    rw [latticeCube, card_qbox]
    positivity
  -- the pointwise bound by the sum over tiles
  have hreal : |∑ x ∈ openBox d L, m x * F x * (trialFunction L r ū uD x - ū x)| ≤
      ∑ y ∈ tileIndex d L r, ∑ x ∈ latticeCube (tileCorner r y) r,
        |m x * F x * (uD y x - affine (tileSlope ū r y) x)| := by
    have e1 : ∀ x, m x * F x * (trialFunction L r ū uD x - ū x) =
        ∑ y ∈ tileIndex d L r, if x ∈ latticeCube (tileCorner r y) r then
          m x * F x * (uD y x - affine (tileSlope ū r y) x) else 0 := fun x => by
      unfold trialFunction
      rw [add_sub_cancel_left, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs <;> simp
    simp only [e1]
    rw [Finset.sum_comm]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have e2 : ∀ x, |if x ∈ latticeCube (tileCorner r y) r then
        m x * F x * (uD y x - affine (tileSlope ū r y) x) else 0| =
        if x ∈ latticeCube (tileCorner r y) r then
          |m x * F x * (uD y x - affine (tileSlope ū r y) x)| else 0 := fun x => by
      split_ifs <;> simp
    simp only [e2]
    rw [Finset.sum_ite_mem]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      fun x _ _ => abs_nonneg _
  -- the bound on each tile
  have htile : ∀ y ∈ tileIndex d L r,
      ENNReal.ofReal (∑ x ∈ latticeCube (tileCorner r y) r,
        |m x * F x * (uD y x - affine (tileSlope ū r y) x)|) ≤
      ENNReal.ofReal B * (((latticeCube (tileCorner r y) r).card : ENNReal) *
        avg (latticeCube (tileCorner r y) r) (fun x => ENNReal.ofReal (m x)) ^ (1 / 2 : ℝ) *
        (ENNReal.ofReal (C * (r : ℝ) ^ 2) *
          localNorm (2 * d) (latticeCube (tileCorner r y) r) (fun x => ENNReal.ofReal (m x)) *
          localNorm (2 * d) (latticeCube (tileCorner r y) r) (nuField c) *
          ENNReal.ofReal (cubeEnergy c (tileCorner r y) r
            (affine (tileSlope ū r y)))) ^ (1 / 2 : ℝ)) := by
    intro y _
    refine (ofReal_sum_abs_mul_le_card_mul_avg_rpow _ (hcard y) m
      (fun x => uD y x - affine (tileSlope ū r y) x) F hm B hB hF).trans ?_
    gcongr
    refine (hC c hc m hm (tileCorner r y) r hr
      (fun x => uD y x - affine (tileSlope ū r y) x) fun x hx => ?_).trans ?_
    · rw [(hpair y).2.2.1 x hx, sub_self]
    · gcongr
      exact cubeEnergy_sub_affine_le hc (hpair y)
  rw [abs_mul, abs_of_nonneg (inv_nonneg.2 (pow_nonneg (Nat.cast_nonneg L) d)),
    ENNReal.ofReal_mul (inv_nonneg.2 (pow_nonneg (Nat.cast_nonneg L) d)),
    ENNReal.ofReal_mul (inv_nonneg.2 (pow_nonneg (Nat.cast_nonneg L) d)), mul_assoc]
  refine mul_le_mul_right ?_ _
  calc ENNReal.ofReal |∑ x ∈ openBox d L, m x * F x * (trialFunction L r ū uD x - ū x)|
      ≤ ENNReal.ofReal (∑ y ∈ tileIndex d L r, ∑ x ∈ latticeCube (tileCorner r y) r,
        |m x * F x * (uD y x - affine (tileSlope ū r y) x)|) := ENNReal.ofReal_le_ofReal hreal
    _ = ∑ y ∈ tileIndex d L r, ENNReal.ofReal (∑ x ∈ latticeCube (tileCorner r y) r,
        |m x * F x * (uD y x - affine (tileSlope ū r y) x)|) :=
        ENNReal.ofReal_sum_of_nonneg fun y _ =>
          Finset.sum_nonneg fun x _ => abs_nonneg _
    _ ≤ ∑ y ∈ tileIndex d L r, ENNReal.ofReal B * (((latticeCube (tileCorner r y) r).card :
          ENNReal) * avg (latticeCube (tileCorner r y) r) (fun x => ENNReal.ofReal (m x)) ^
            (1 / 2 : ℝ) * (ENNReal.ofReal (C * (r : ℝ) ^ 2) *
          localNorm (2 * d) (latticeCube (tileCorner r y) r) (fun x => ENNReal.ofReal (m x)) *
          localNorm (2 * d) (latticeCube (tileCorner r y) r) (nuField c) *
          ENNReal.ofReal (cubeEnergy c (tileCorner r y) r
            (affine (tileSlope ū r y)))) ^ (1 / 2 : ℝ)) := Finset.sum_le_sum htile
    _ = _ := by rw [Finset.mul_sum]

end LatticeHC

end
