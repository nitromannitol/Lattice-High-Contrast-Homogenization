import LatticeHC.Support.TwoScale.DirichletRate
import LatticeHC.Frozen.CoarseGrainedRate
import LatticeHC.Frozen.EffectiveConductivity

/-!
# The general homogenization theorem, assembled

`LatticeHC.general_homogenization_provider` has exactly the statement of the frozen anchor
`LatticeHC.Frozen.general_homogenization` (`t:general`): `κ` comes from the coarse rate,
`θ = min(1/2, κ/(1+κ))`, `A_* = D Id` from the effective conductivity, and the two rates
from `exists_bracket_rate` and `exists_dirichlet_rate`.
-/

noncomputable section

open LatticeHC LatticeProb MeasureTheory in
open scoped Matrix.Norms.L2Operator in
/-- **The general homogenization theorem** (provider of `LatticeHC.Frozen.general_homogenization`):
`θ = min(1/2, κ/(1+κ))` with `κ` of `coarse_grained_rate`; for each law, `D` and its coarse rate
from `coarse_grained_rate`, `A_* = D Id` by `effective_conductivity`, (e:general-dirichlet) by
`exists_dirichlet_rate` and (e:general-bracket) by `exists_bracket_rate`. -/
theorem LatticeHC.general_homogenization_provider {d : ℕ} (hd : 3 ≤ d)
    (hSch : LatticeHC.External.SchauderInterior d) (γ : ℝ) (hγ : 0 < γ) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 2 ∧ ∀ M : ℝ, 2 ≤ M → ∃ C : ℝ,
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (τ : LatticeAction d μ) (c : Ω → Edge d → ℝ) (m : Ω → Site d → ℝ)
        (cR : ℕ → Ω → Edge d → ℝ) (hcm : ∀ e, Measurable fun ω => c ω e),
        (∀ x, Measurable fun ω => m ω x) → (∀ R e, Measurable fun ω => cR R ω e) →
        IsStationary τ c → (∀ ω e, 0 < c ω e) → (∀ ω x, 0 < m ω x) →
        (∀ R ω e, 0 < cR R ω e) →
        HypH1 d M μ c m cR → HypH2 d γ M μ c cR → HypH3 d M μ c m →
      ∃ D : ℝ, D ∈ Set.Icc M⁻¹ M ∧
        (∃ hint : ∀ j, Integrable (fun ω => c ω (0, j)) μ,
          effConductivity τ c hcm hint = D • (1 : Matrix (Fin d) (Fin d) ℝ)) ∧
        ∀ L : ℕ, 2 ≤ L → ∀ f : Euc d → ℝ, Sobolev.IsTestFn (unitCube d) f →
        ∀ uL : Ω → Site d → ℝ, (∀ ω x, x ∉ openBox d L → uL ω x = 0) →
          (∀ ω, ∀ x ∈ openBox d L, (L : ℝ) ^ 2 * condLaplacian (c ω) (uL ω) x =
              m ω x * f ((L : ℝ)⁻¹ • toEuc x)) →
          (∫⁻ ω, ENNReal.ofReal ((L : ℝ) ^ (-(d : ℝ)) * ∑ x ∈ openBox d L,
              m ω x * (uL ω x - dirichletInverse D f ((L : ℝ)⁻¹ • toEuc x)) ^ 2) ∂μ)
                ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (C * c3Norm f * (L : ℝ) ^ (-(θ / 3))) ∧
          ∫⁻ ω, ‖(L : ℝ) ^ (-((d : ℝ) + 2)) * ∑ x ∈ openBox d L, ∑ z ∈ openBox d L,
                m ω x * f ((L : ℝ)⁻¹ • toEuc x) * dirichletGreen (c ω) (openBox d L) x z *
                  (m ω z * f ((L : ℝ)⁻¹ • toEuc z)) - dirichletForm D f‖ₑ ∂μ ≤
            ENNReal.ofReal (C * c3Norm f ^ 2 * (L : ℝ) ^ (-θ)) := by
  obtain ⟨κ, hκ, hrate⟩ := LatticeHC.Frozen.coarse_grained_rate hd γ hγ
  refine ⟨min (1 / 2) (κ / (1 + κ)), lt_min (by norm_num) (by positivity), min_le_left _ _,
    fun M hM => ?_⟩
  obtain ⟨Crate, hCrate⟩ := hrate M hM
  obtain ⟨C₁, hC₁⟩ := exists_bracket_rate hd hSch hκ M hM (max Crate 0) (le_max_right _ _)
  obtain ⟨C₂, hC₂⟩ := exists_dirichlet_rate hd hSch hκ M hM (max Crate 0) (le_max_right _ _)
  refine ⟨max C₁ C₂, ?_⟩
  intro Ω _ μ _ τ c m cR hcm hmm hcRm hst hc hm hcR h1 h2 h3
  obtain ⟨D, hD, hDrate⟩ := hCrate μ τ c m cR hc hcm hmm hcRm hst hm hcR h1 h2
  have hrate' : ∀ ℓ : ℕ, 2 ≤ ℓ → ∀ z : Site d,
      ∫⁻ ω, ‖coarseA (c ω) z ℓ (fun e _ => hc ω e) - D • (1 : Matrix (Fin d) (Fin d) ℝ)‖ₑ ∂μ +
          ∫⁻ ω, ‖coarseB (c ω) z ℓ (fun e _ => hc ω e) -
            D⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)‖ₑ ∂μ ≤
        ENNReal.ofReal (max Crate 0 * (ℓ : ℝ) ^ (-κ)) := fun ℓ hℓ z =>
    (hDrate ℓ hℓ z).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)))
  refine ⟨D, hD, LatticeHC.Frozen.effective_conductivity hd γ hγ M hM μ τ c m cR hc hcm hmm
    hcRm hst hm hcR h1 h2 D hD κ Crate hκ hDrate, ?_⟩
  intro L hL f hf uL huL0 huL
  have hf0 : 0 ≤ c3Norm f := (abs_nonneg _).trans (abs_le_c3Norm hf 0)
  refine ⟨(hC₂ μ c m cR hc hcm hmm hm h1 h3 D hD hrate' L hL f hf uL huL0 huL).trans ?_,
    (hC₁ μ c m cR hc hcm hmm hm h1 h3 D hD hrate' L hL f hf uL huL0 huL).trans ?_⟩
  · refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hf0) (Real.rpow_nonneg (by positivity) _))
  · refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      (Real.rpow_nonneg (by positivity) _))
