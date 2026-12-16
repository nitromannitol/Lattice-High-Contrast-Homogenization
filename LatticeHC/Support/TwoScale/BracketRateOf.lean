import LatticeHC.Support.TwoScale.BracketRate
import LatticeHC.Support.TwoScale.HomogenizedDataOf

/-!
# The bracket rate for one law, from the bounds on the Dirichlet inverse

`exists_bracket_rate` with the interior Schauder hypothesis replaced by the two bounds on the
Dirichlet inverse that it is used for.
-/

open LatticeProb MeasureTheory
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- `exists_bracket_rate` with the Schauder hypothesis replaced by the two Dirichlet-inverse bounds
it is used for. -/
theorem exists_bracket_rate_of (hd : 3 ≤ d) (hB : DirichletInverseBounds d)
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
  obtain ⟨C₇, hC₇, h7⟩ := exists_homogenized_discrete_bounds_of hd hB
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
