import LatticeHC.Support.TwoScale.BracketMean
import LatticeHC.Support.TwoScale.HomogenizedData
import LatticeHC.Support.TwoScale.OptimizerMeasurable
import LatticeHC.Support.TwoScale.TileSize
import LatticeHC.Support.TwoScale.WeightMoment

/-!
# The bracket rate for one law

Estimate `(e:general-bracket)`: for a law satisfying (H1), (H3) and the coarse rate `C_rate ℓ^{−κ}`
with constant `D ∈ [M⁻¹, M]`, the bracket of `m f_L` is within `C ‖f‖²_{C³} L^{−θ}` of
`∫_Q f (−DΔ_Q)⁻¹ f` in mean, `θ = min(1/2, κ/(1+κ))`.
-/

open LatticeProb MeasureTheory
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- The arithmetic of the bracket rate: if `x = r/L ≤ 2t`, `y = 1/√L ≤ t`, `e = r^{-κ} ≤ t₂ t`
and `1/L ≤ t`, then the two-scale error `C₁ (1 + D²) P (K + a)² (x + y + C_rate e)` with
`K = C₇ a / D`, plus the Riemann-sum error `C₇ a² / (D L)`, is at most `C a² t` for the constant
obtained by `D ≤ M` and `D⁻¹ ≤ M`. -/
theorem two_scale_add_riemann_error_le_mul {C₁ C₇ M P Crate D a x y e L t t₂ : ℝ} (hC₁ : 0 ≤ C₁)
    (hC₇ : 0 ≤ C₇) (hP : 0 ≤ P) (hCrate : 0 ≤ Crate) (ha : 0 ≤ a) (hD : 0 < D)
    (hDM : D ≤ M) (hDinv : D⁻¹ ≤ M) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (he0 : 0 ≤ e)
    (hx : x ≤ 2 * t) (hy : y ≤ t) (he : e ≤ t₂ * t) (hL : 0 < L) (hl : 1 / L ≤ t) :
    C₁ * (1 + D ^ 2) * P * (C₇ * a / D + a) ^ 2 * (x + y + Crate * e) + C₇ * a ^ 2 / (D * L) ≤
      (C₁ * (1 + M ^ 2) * P * (C₇ * M + 1) ^ 2 * (3 + t₂ * Crate) + C₇ * M) * a ^ 2 * t := by
  have ht : 0 ≤ t := le_trans (by positivity) hl
  have hM : 0 ≤ M := hD.le.trans hDM
  have hD2 : 1 + D ^ 2 ≤ 1 + M ^ 2 := by gcongr
  have hK3 := sq_div_add_le_mul_sq hC₇ ha hD hDinv
  have hA : C₁ * (1 + D ^ 2) * P * (C₇ * a / D + a) ^ 2 ≤
      C₁ * (1 + M ^ 2) * P * (a ^ 2 * (C₇ * M + 1) ^ 2) := by
    gcongr
  have hA0 : 0 ≤ C₁ * (1 + D ^ 2) * P * (C₇ * a / D + a) ^ 2 := by positivity
  have hA2 : 0 ≤ C₁ * (1 + M ^ 2) * P * (a ^ 2 * (C₇ * M + 1) ^ 2) := by positivity
  have hS := tile_errors_add_le hCrate hx hy he
  have hS0 : 0 ≤ x + y + Crate * e := by positivity
  have h1 := mul_le_mul hA hS hS0 hA2
  have h2 : C₇ * a ^ 2 / (D * L) ≤ C₇ * M * a ^ 2 * t := by
    have e1 : C₇ * a ^ 2 / (D * L) = C₇ * a ^ 2 * (D⁻¹ * (1 / L)) := by
      field_simp
    rw [e1]
    have h3 : D⁻¹ * (1 / L) ≤ M * t := mul_le_mul hDinv hl (by positivity) hM
    calc C₇ * a ^ 2 * (D⁻¹ * (1 / L)) ≤ C₇ * a ^ 2 * (M * t) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = C₇ * M * a ^ 2 * t := by ring
  calc _ ≤ C₁ * (1 + M ^ 2) * P * (a ^ 2 * (C₇ * M + 1) ^ 2) * ((3 + t₂ * Crate) * t) +
          C₇ * M * a ^ 2 * t := add_le_add h1 h2
    _ = _ := by ring

/-- Triangle inequality in expectation: if `E |Q − q| ≤ A` and `|q − v| ≤ B` then
`E ‖Q − v‖ ≤ A + B` on a probability space. -/
theorem lintegral_enorm_sub_le_add {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Q : Ω → ℝ) {q v A B : ℝ} (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hA : ∫⁻ ω, ENNReal.ofReal |Q ω - q| ∂μ ≤ ENNReal.ofReal A) (hB : |q - v| ≤ B) :
    ∫⁻ ω, ‖Q ω - v‖ₑ ∂μ ≤ ENNReal.ofReal (A + B) := by
  calc ∫⁻ ω, ‖Q ω - v‖ₑ ∂μ ≤ ∫⁻ ω, (ENNReal.ofReal |Q ω - q| + ENNReal.ofReal B) ∂μ := by
        refine lintegral_mono fun ω => ?_
        rw [Real.enorm_eq_ofReal_abs]
        calc ENNReal.ofReal |Q ω - v| ≤ ENNReal.ofReal (|Q ω - q| + B) :=
              ENNReal.ofReal_le_ofReal ((abs_sub_le _ q _).trans (add_le_add_right hB _))
          _ ≤ _ := ENNReal.ofReal_add_le
    _ = ∫⁻ ω, ENNReal.ofReal |Q ω - q| ∂μ + ENNReal.ofReal B := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ ENNReal.ofReal A + ENNReal.ofReal B := by gcongr
    _ = ENNReal.ofReal (A + B) := (ENNReal.ofReal_add hA0 hB0).symm

/-- **The bracket rate for one law** (`(e:general-bracket)`): for `κ > 0`, `M ≥ 2` and `C_rate ≥ 0`
there is `C` such that, for every law satisfying the standing assumptions, (H1) and (H3), and every
`D ∈ [M⁻¹, M]` whose cubes of side `ℓ ≥ 2` have coarse rate `C_rate ℓ^{−κ}`, the bracket of `m f_L`
satisfies `E |L^{−(d+2)} (m f_L)ᵀ g_{U_L} (m f_L) − ∫_Q f (−DΔ_Q)⁻¹ f| ≤ C ‖f‖²_{C³} L^{−θ}` with
`θ = min(1/2, κ/(1+κ))`: tiles of side `r ≈ L^{1/(1+κ)}` (`exists_tile_size`), the homogenized
discrete solution (`exists_discrete_dirichlet_solution`, `exists_homogenized_discrete_bounds`),
optimizer pairs chosen on every tile (measurable by `measurable_optimizer_of_isOptimizerPair`),
moments from (H1), and `exists_lintegral_abs_bracket_sub_le`. -/
theorem exists_bracket_rate (hd : 3 ≤ d) (hSch : LatticeHC.External.SchauderInterior d)
    {κ : ℝ} (hκ : 0 < κ) (M : ℝ) (hM : 2 ≤ M) (Crate : ℝ) (hCrate : 0 ≤ Crate) :
    ∃ C : ℝ, ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (c : Ω → Edge d → ℝ) (m : Ω → Site d → ℝ) (cR : ℕ → Ω → Edge d → ℝ)
      (hc : ∀ ω e, 0 < c ω e), (∀ e, Measurable fun ω => c ω e) →
      (∀ x, Measurable fun ω => m ω x) → (∀ ω x, 0 < m ω x) →
      HypH1 d M μ c m cR → HypH3 d M μ c m → ∀ D : ℝ, D ∈ Set.Icc M⁻¹ M →
      (∀ ℓ : ℕ, 2 ≤ ℓ → ∀ z : Site d,
        ∫⁻ ω, ‖coarseA (c ω) z ℓ (fun e _ => hc ω e) - D • (1 : Matrix (Fin d) (Fin d) ℝ)‖ₑ ∂μ +
            ∫⁻ ω, ‖coarseB (c ω) z ℓ (fun e _ => hc ω e) -
              D⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)‖ₑ ∂μ ≤
          ENNReal.ofReal (Crate * (ℓ : ℝ) ^ (-κ))) →
      ∀ L : ℕ, 2 ≤ L → ∀ f : Euc d → ℝ, Sobolev.IsTestFn (unitCube d) f →
      ∀ uL : Ω → Site d → ℝ, (∀ ω x, x ∉ openBox d L → uL ω x = 0) →
        (∀ ω, ∀ x ∈ openBox d L, (L : ℝ) ^ 2 * condLaplacian (c ω) (uL ω) x =
            m ω x * f ((L : ℝ)⁻¹ • toEuc x)) →
        ∫⁻ ω, ‖(L : ℝ) ^ (-((d : ℝ) + 2)) * ∑ x ∈ openBox d L, ∑ z ∈ openBox d L,
              m ω x * f ((L : ℝ)⁻¹ • toEuc x) * dirichletGreen (c ω) (openBox d L) x z *
                (m ω z * f ((L : ℝ)⁻¹ • toEuc z)) - dirichletForm D f‖ₑ ∂μ ≤
          ENNReal.ofReal (C * c3Norm f ^ 2 * (L : ℝ) ^ (-min (1 / 2) (κ / (1 + κ)))) := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_lintegral_abs_bracket_sub_le (d := d) hd
  obtain ⟨C₇, hC₇, h7⟩ := exists_homogenized_discrete_bounds hd hSch
  refine ⟨C₁ * (1 + M ^ 2) * M ^ (2 * d + 3) * (C₇ * M + 1) ^ 2 * (3 + 2 ^ κ * Crate) +
    C₇ * M, ?_⟩
  intro Ω _ μ _ c m cR hc hcm hmm hm0 hH1 hH3 D hD hrate L hL f hf uL huL0 huL
  have hd1 : 1 ≤ d := by omega
  have hM0 : 0 < M := by linarith
  have hDpos : 0 < D := lt_of_lt_of_le (inv_pos.2 hM0) hD.1
  have hDinv : D⁻¹ ≤ M := (inv_le_comm₀ hM0 hDpos).1 hD.1
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hL0 : (0 : ℝ) < L := by linarith
  obtain ⟨r, hr2, hrL, hr1, hr2'⟩ := exists_tile_size hκ L hL
  obtain ⟨ū, hū0, hū⟩ := exists_discrete_dirichlet_solution hd1 L D hDpos
    (fun x => f ((L : ℝ)⁻¹ • toEuc x))
  obtain ⟨-, hb0, hb1, hb2, hb3⟩ := h7 D hDpos f hf L (by omega) ū hū0 hū
  have ha0 : 0 ≤ c3Norm f := (abs_nonneg _).trans (abs_le_c3Norm hf 0)
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hP : momentExp d = 64 * ((d : ℝ) + 1) := rfl
  have hmom : ∀ q : ℝ, 0 ≤ q → q ≤ momentExp d → MomentBound μ c M q :=
    fun q hq hqP => momentBound_of_hypH1_c hcm hH1 hq hqP
  have hwm := lintegral_weight_rpow_le_of_hypH1 hd1 hmm hH1 (q := 2 * (d : ℝ)) (by positivity)
    (by rw [hP]; linarith)
  choose uN uD hpair using fun (ω : Ω) (y : Fin d → ℕ) =>
    exists_isOptimizerPair (c ω) (tileCorner r y) r (fun e _ => hc ω e) (tileSlope ū r y)
      (D • tileSlope ū r y)
  have hmeasD : ∀ y x, x ∈ latticeCube (tileCorner r y) r → Measurable fun ω => uD ω y x :=
    fun y x hx => measurable_optimizer_of_isOptimizerPair hd1 c hc hcm (tileCorner r y) r
      (tileSlope ū r y) (D • tileSlope ū r y) (fun ω => uN ω y) (fun ω => uD ω y)
      (fun ω => hpair ω y) x hx
  have hCr0 : 0 ≤ Crate * (r : ℝ) ^ (-κ) :=
    mul_nonneg hCrate (Real.rpow_nonneg (Nat.cast_nonneg r) _)
  have hbr := h1 μ c hc hcm m (fun ω x => (hm0 ω x).le) hmm M (by linarith)
    (hmom 1 zero_le_one (by rw [hP]; linarith)) (hmom 2 zero_le_two (by rw [hP]; linarith))
    (hmom (2 * (d : ℝ)) (by positivity) (by rw [hP]; linarith)) hwm
    (fun U a ha => (hH3.2 U a ha).2) D hDpos.le L r hr2 hrL (Crate * (r : ℝ) ^ (-κ)) hCr0
    (fun y _ => hrate r hr2 (tileCorner r y)) ū (fun x => f ((L : ℝ)⁻¹ • toEuc x)) hū0 hū
    (C₇ * c3Norm f / D) (c3Norm f) (by positivity) ha0 hb0 hb1 hb2
    (fun x => abs_le_c3Norm hf _) uN uD hpair hmeasD uL huL0 huL
  obtain ⟨hs1, hs2, hs3, -⟩ := rpow_rates_le_rpow_neg_theta (κ := κ) hLr
  have hrle : (r : ℝ) ^ (-κ) ≤ 2 ^ κ * (L : ℝ) ^ (-min (1 / 2) (κ / (1 + κ))) :=
    hr2'.trans (mul_le_mul_of_nonneg_left hs1 (by positivity))
  have hcol := two_scale_add_riemann_error_le_mul (C₁ := C₁) (C₇ := C₇) (M := M)
    (P := M ^ (2 * d + 3)) (Crate := Crate) (D := D) (a := c3Norm f) (x := (r : ℝ) / L)
    (y := 1 / Real.sqrt L) (e := (r : ℝ) ^ (-κ)) (L := (L : ℝ))
    (t := (L : ℝ) ^ (-min (1 / 2) (κ / (1 + κ))))
    (t₂ := 2 ^ κ) hC₁ hC₇ (by positivity) hCrate ha0 hDpos hD.2 hDinv (by positivity)
    (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg r) _) (hr1.trans (by linarith)) hs2 hrle
    hL0 hs3
  refine le_trans (lintegral_enorm_sub_le_add μ _ (by positivity) (by positivity) hbr hb3) ?_
  exact ENNReal.ofReal_le_ofReal hcol

end LatticeHC

end
