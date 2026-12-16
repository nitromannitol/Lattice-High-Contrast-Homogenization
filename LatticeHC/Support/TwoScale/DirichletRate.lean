import LatticeHC.Support.TwoScale.BracketRate
import LatticeHC.Support.TwoScale.DirichletMean

/-!
# The Dirichlet rate for one law

Equation `e:general-dirichlet`: for a law satisfying (H1), (H3) and the coarse rate
`C_rate ℓ^{−κ}` with constant `D ∈ [M⁻¹, M]`, `(E L^{−d} Σ m |u_L − u(·/L)|²)^{1/2} ≤ C ‖f‖_{C³}
L^{−θ/3}`, `θ = min(1/2, κ/(1+κ))`.
-/

open LatticeProb MeasureTheory
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- The exponent identity `(L^{-θ})^{2/3} = (L^{-θ/3})²` for `L ≥ 0`. -/
theorem rpow_neg_theta_two_thirds {L θ : ℝ} (hL : 0 ≤ L) :
    (L ^ (-θ)) ^ (2 / 3 : ℝ) = (L ^ (-(θ / 3))) ^ 2 := by
  rw [← Real.rpow_mul hL, ← Real.rpow_natCast, ← Real.rpow_mul hL]
  congr 1
  push_cast
  ring

/-- If the three tile errors `x = r/L`, `e = r^{-κ}` and `l = 1/L` are at most `2t`, `t₂ t` and `t`,
and `t^{2/3} = s²`, then `(x + C_rate e + l)^{2/3} ≤ (3 + t₂ C_rate)^{2/3} s²`. -/
theorem tile_error_rpow_le {Crate x e l t t₂ s : ℝ} (hCrate : 0 ≤ Crate) (ht₂ : 0 ≤ t₂)
    (hx0 : 0 ≤ x) (he0 : 0 ≤ e) (hl0 : 0 ≤ l) (hx : x ≤ 2 * t) (he : e ≤ t₂ * t) (hl : l ≤ t)
    (hts : t ^ (2 / 3 : ℝ) = s ^ 2) :
    (x + Crate * e + l) ^ (2 / 3 : ℝ) ≤ (3 + t₂ * Crate) ^ (2 / 3 : ℝ) * s ^ 2 := by
  have ht : 0 ≤ t := hl0.trans hl
  have hS : x + Crate * e + l ≤ (3 + t₂ * Crate) * t := by
    have := tile_errors_add_le hCrate hx hl he
    linarith
  calc (x + Crate * e + l) ^ (2 / 3 : ℝ)
      ≤ ((3 + t₂ * Crate) * t) ^ (2 / 3 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hS (by norm_num)
    _ = (3 + t₂ * Crate) ^ (2 / 3 : ℝ) * t ^ (2 / 3 : ℝ) := Real.mul_rpow (by positivity) ht
    _ = (3 + t₂ * Crate) ^ (2 / 3 : ℝ) * s ^ 2 := by rw [hts]

/-- The arithmetic of the Dirichlet rate: with `Y ≤ Y₀ s²`, `1/L ≤ s`, `D ≤ M` and `D⁻¹ ≤ M`, the
bound `C₀ (1 + D²) P ((K + a)² Y + ε²)` with `K = C₇ a / D` and `ε = C₇ a / (D L²)` is at most
`C₀ (1 + M²) P ((C₇ M + 1)² Y₀ + C₇² M²) a² s²`. -/
theorem dirichlet_error_le_const_mul_sq_mul_sq {C₀ C₇ M P D a Y Y₀ L s : ℝ} (hC₀ : 0 ≤ C₀)
    (hC₇ : 0 ≤ C₇) (hP : 0 ≤ P) (ha : 0 ≤ a) (hD : 0 < D) (hDM : D ≤ M) (hDinv : D⁻¹ ≤ M)
    (hY0 : 0 ≤ Y) (hY₀ : 0 ≤ Y₀) (hY : Y ≤ Y₀ * s ^ 2) (hL : 1 ≤ L) (hs : 1 / L ≤ s) :
    C₀ * (1 + D ^ 2) * P * ((C₇ * a / D + a) ^ 2 * Y + (C₇ * a / (D * L ^ 2)) ^ 2) ≤
      C₀ * (1 + M ^ 2) * P * ((C₇ * M + 1) ^ 2 * Y₀ + C₇ ^ 2 * M ^ 2) * a ^ 2 * s ^ 2 := by
  have hL0 : 0 < L := by linarith
  have hM : 0 ≤ M := hD.le.trans hDM
  have hw0 : 0 < 1 / L := by positivity
  have hw1 : 1 / L ≤ 1 := by rw [div_le_one hL0]; exact hL
  have hs0 : 0 ≤ s := hw0.le.trans hs
  have hD2 : 1 + D ^ 2 ≤ 1 + M ^ 2 := by gcongr
  have hK3 := sq_div_add_le_mul_sq hC₇ ha hD hDinv
  have h1 : (C₇ * a / D + a) ^ 2 * Y ≤ (a ^ 2 * (C₇ * M + 1) ^ 2) * (Y₀ * s ^ 2) :=
    mul_le_mul hK3 hY hY0 (by positivity)
  have he : C₇ * a / (D * L ^ 2) = C₇ * a * D⁻¹ * (1 / L) ^ 2 := by
    field_simp
  have he0 : 0 ≤ C₇ * a / (D * L ^ 2) := by positivity
  have he1 : C₇ * a / (D * L ^ 2) ≤ C₇ * a * M * (1 / L) ^ 2 := by
    rw [he]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDinv (by positivity))
      (by positivity)
  have hw4 : ((1 / L) ^ 2) ^ 2 ≤ s ^ 2 := by
    have h2 : (1 / L) ^ 2 ≤ 1 / L := by nlinarith
    have h3 : ((1 / L) ^ 2) ^ 2 ≤ (1 / L) ^ 2 := by nlinarith [sq_nonneg ((1 / L) ^ 2)]
    exact h3.trans (pow_le_pow_left₀ hw0.le hs 2)
  have h4 : (C₇ * a / (D * L ^ 2)) ^ 2 ≤ (C₇ * a * M) ^ 2 * s ^ 2 := by
    calc (C₇ * a / (D * L ^ 2)) ^ 2 ≤ (C₇ * a * M * (1 / L) ^ 2) ^ 2 :=
          pow_le_pow_left₀ he0 he1 2
      _ = (C₇ * a * M) ^ 2 * ((1 / L) ^ 2) ^ 2 := by ring
      _ ≤ (C₇ * a * M) ^ 2 * s ^ 2 := mul_le_mul_of_nonneg_left hw4 (by positivity)
  have h5 : (C₇ * a / D + a) ^ 2 * Y + (C₇ * a / (D * L ^ 2)) ^ 2 ≤
      (a ^ 2 * (C₇ * M + 1) ^ 2) * (Y₀ * s ^ 2) + (C₇ * a * M) ^ 2 * s ^ 2 := add_le_add h1 h4
  have h6 : 0 ≤ (C₇ * a / D + a) ^ 2 * Y + (C₇ * a / (D * L ^ 2)) ^ 2 := by positivity
  have h7 : 0 ≤ (a ^ 2 * (C₇ * M + 1) ^ 2) * (Y₀ * s ^ 2) + (C₇ * a * M) ^ 2 * s ^ 2 := by
    positivity
  calc C₀ * (1 + D ^ 2) * P * ((C₇ * a / D + a) ^ 2 * Y + (C₇ * a / (D * L ^ 2)) ^ 2)
      ≤ C₀ * (1 + M ^ 2) * P * ((a ^ 2 * (C₇ * M + 1) ^ 2) * (Y₀ * s ^ 2) +
          (C₇ * a * M) ^ 2 * s ^ 2) :=
        mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hD2 hC₀) le_rfl hP (by positivity))
          h5 h6 (by positivity)
    _ = C₀ * (1 + M ^ 2) * P * ((C₇ * M + 1) ^ 2 * Y₀ + C₇ ^ 2 * M ^ 2) * a ^ 2 * s ^ 2 := by
        ring

/-- The square root of `ofReal E` with `E ≤ A a² s²` is at most `ofReal (√A · a · s)`. -/
theorem ofReal_rpow_half_le {A a s E : ℝ} (hA : 0 ≤ A) (ha : 0 ≤ a) (hs : 0 ≤ s)
    (hE : E ≤ A * a ^ 2 * s ^ 2) :
    (ENNReal.ofReal E) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (Real.sqrt A * a * s) := by
  have hsq : A * a ^ 2 * s ^ 2 = (Real.sqrt A * a * s) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hA]
  calc (ENNReal.ofReal E) ^ (1 / 2 : ℝ)
      ≤ (ENNReal.ofReal (A * a ^ 2 * s ^ 2)) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hE) (by norm_num)
    _ = ENNReal.ofReal ((A * a ^ 2 * s ^ 2) ^ (1 / 2 : ℝ)) :=
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)
    _ = ENNReal.ofReal (Real.sqrt A * a * s) := by
        rw [hsq, ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]

/-- **The Dirichlet rate for one law** (`e:general-dirichlet`): for `κ > 0`, `M ≥ 2` and
`C_rate ≥ 0` there is `C` such that, for every law satisfying the standing assumptions, (H1) and
(H3), and every `D ∈ [M⁻¹, M]` whose cubes of side `ℓ ≥ 2` have coarse rate `C_rate ℓ^{−κ}`, the
solution `u_L` of `L² L_c u_L = m f_L` satisfies
`(E L^{−d} Σ_{x ∈ U_L} m_x |u_L(x) − u(x/L)|²)^{1/2} ≤ C ‖f‖_{C³} L^{−θ/3}` with
`u = (−DΔ_Q)⁻¹ f` and `θ = min(1/2, κ/(1+κ))`: the expected Dirichlet error for a fixed tile size
(`exists_lintegral_dirichlet_sub_le`) with the tile size of `exists_tile_size`, the homogenized
discrete solution (`ε = C‖f‖_{C³}/(D L²)`), optimizer pairs chosen on every tile, and moments from
(H1). -/
theorem exists_dirichlet_rate (hd : 3 ≤ d)
    (hSch : LatticeHC.External.SchauderInterior d)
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
        (∫⁻ ω, ENNReal.ofReal ((L : ℝ) ^ (-(d : ℝ)) * ∑ x ∈ openBox d L,
            m ω x * (uL ω x - dirichletInverse D f ((L : ℝ)⁻¹ • toEuc x)) ^ 2) ∂μ)
              ^ (1 / 2 : ℝ) ≤
          ENNReal.ofReal (C * c3Norm f * (L : ℝ) ^ (-(min (1 / 2) (κ / (1 + κ)) / 3))) := by
  obtain ⟨C₀, hC₀, h0⟩ := exists_lintegral_dirichlet_sub_le hd
  obtain ⟨C₇, hC₇, h7⟩ := exists_homogenized_discrete_bounds hd hSch
  refine ⟨Real.sqrt (C₀ * (1 + M ^ 2) * M ^ (2 * d + 3) *
    ((C₇ * M + 1) ^ 2 * (3 + 2 ^ κ * Crate) ^ (2 / 3 : ℝ) + C₇ ^ 2 * M ^ 2)), ?_⟩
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
  obtain ⟨hb, -, hb1, hb2, -⟩ := h7 D hDpos f hf L (by omega) ū hū0 hū
  have ha0 : 0 ≤ c3Norm f := (abs_nonneg _).trans (abs_le_c3Norm hf 0)
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hP : momentExp d = 64 * ((d : ℝ) + 1) := rfl
  have hmom : ∀ q : ℝ, 0 ≤ q → q ≤ momentExp d → MomentBound μ c M q :=
    fun q hq hqP => momentBound_of_hypH1_c hcm hH1 hq hqP
  have hwm := lintegral_weight_rpow_le_of_hypH1 hd1 hmm hH1 (q := 2 * (d : ℝ)) (by positivity)
    (by rw [hP]; linarith)
  have hwm' := lintegral_weight_rpow_le_of_hypH1 hd1 hmm hH1 (q := 12 * (d : ℝ)) (by positivity)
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
  have hbd := h0 μ c hc hcm m (fun ω x => (hm0 ω x).le) hmm M (by linarith)
    (hmom 1 zero_le_one (by rw [hP]; linarith)) (hmom 2 zero_le_two (by rw [hP]; linarith))
    (hmom (2 * (d : ℝ)) (by positivity) (by rw [hP]; linarith))
    (hmom (12 * (d : ℝ)) (by positivity) (by rw [hP]; linarith)) hwm hwm'
    (fun U a ha => (hH3.2 U a ha).1) (fun U a ha => (hH3.2 U a ha).2) D L r hr2 hrL
    (Crate * (r : ℝ) ^ (-κ)) hCr0 (fun y _ => hrate r hr2 (tileCorner r y)) ū
    (fun x => f ((L : ℝ)⁻¹ • toEuc x)) hū0 hū (C₇ * c3Norm f / D) (c3Norm f) (by positivity)
    ha0 hb1 hb2 (fun x => abs_le_c3Norm hf _) uN uD hpair hmeasD uL huL0 huL
    (fun x => dirichletInverse D f ((L : ℝ)⁻¹ • toEuc x)) (C₇ * c3Norm f / (D * (L : ℝ) ^ 2))
    (fun x hx => hb x (mem_latticeCube_of_mem_openBox hx))
  obtain ⟨hs1, -, hs3, hs4⟩ := rpow_rates_le_rpow_neg_theta (κ := κ) hLr
  have hrle : (r : ℝ) ^ (-κ) ≤ 2 ^ κ * (L : ℝ) ^ (-min (1 / 2) (κ / (1 + κ))) :=
    hr2'.trans (mul_le_mul_of_nonneg_left hs1 (by positivity))
  have hY := tile_error_rpow_le (Crate := Crate) (x := (r : ℝ) / L) (e := (r : ℝ) ^ (-κ))
    (l := 1 / (L : ℝ)) (t := (L : ℝ) ^ (-min (1 / 2) (κ / (1 + κ)))) (t₂ := 2 ^ κ)
    (s := (L : ℝ) ^ (-(min (1 / 2) (κ / (1 + κ)) / 3))) hCrate (by positivity) (by positivity)
    (Real.rpow_nonneg (Nat.cast_nonneg r) _) (by positivity) (hr1.trans (by linarith)) hrle hs3
    (rpow_neg_theta_two_thirds hL0.le)
  have hcol := dirichlet_error_le_const_mul_sq_mul_sq (C₀ := C₀) (C₇ := C₇) (M := M)
    (P := M ^ (2 * d + 3)) (D := D) (a := c3Norm f)
    (Y := ((r : ℝ) / L + Crate * (r : ℝ) ^ (-κ) + 1 / L) ^ (2 / 3 : ℝ))
    (Y₀ := (3 + 2 ^ κ * Crate) ^ (2 / 3 : ℝ)) (L := (L : ℝ))
    (s := (L : ℝ) ^ (-(min (1 / 2) (κ / (1 + κ)) / 3))) hC₀ hC₇ (by positivity) ha0 hDpos hD.2
    hDinv (by positivity) (by positivity) hY hLr hs4
  refine le_trans (ENNReal.rpow_le_rpow hbd (by norm_num)) ?_
  exact ofReal_rpow_half_le (by positivity) ha0 (by positivity) hcol

end LatticeHC

end
