import LatticeHC.Model

/-!
# The frozen form of the coarse-grained rate

The provider of `p:coarse` takes fewer standing binders, in another order, and states `D ∈ [M⁻¹, M]`
as two inequalities; this module restates its conclusion in the form of the frozen statement.
-/

universe u

open MeasureTheory ProbabilityTheory LatticeProb Matrix
open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- **`p:coarse` in the form of its frozen statement**, from the conclusion of its provider (which
takes fewer standing binders, in another order, and states `D ∈ [M⁻¹, M]` as two inequalities). -/
theorem coarse_grained_rate_of_provider {d : ℕ} (_hd : 3 ≤ d) (γ : ℝ) (_hγ : 0 < γ)
    (hprov :
        ∃ κ : ℝ, 0 < κ ∧ ∀ M : ℝ, 2 ≤ M → ∃ C : ℝ,
          ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
            (τ : LatticeAction d μ) (c : Ω → Edge d → ℝ) (hc : ∀ ω e, 0 < c ω e)
            (m : Ω → Site d → ℝ) (cR : ℕ → Ω → Edge d → ℝ),
            (∀ e, Measurable fun ω => c ω e) → (∀ R e, Measurable fun ω => cR R ω e) →
            IsStationary τ c → HypH1 d M μ c m cR → HypH2 d γ M μ c cR →
          ∃ D : ℝ, M⁻¹ ≤ D ∧ D ≤ M ∧ ∀ L : ℕ, 2 ≤ L → ∀ z : Site d,
            ∫⁻ ω, ‖coarseA (c ω) z L (fun e _ => hc ω e) - D • (1 : Matrix (Fin d) (Fin d) ℝ)‖ₑ ∂μ +
              ∫⁻ ω, ‖coarseB (c ω) z L (fun e _ => hc ω e) -
                D⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)‖ₑ ∂μ ≤
              ENNReal.ofReal (C * (L : ℝ) ^ (-κ))) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ M : ℝ, 2 ≤ M → ∃ C : ℝ,
      ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (τ : LatticeAction d μ) (c : Ω → Edge d → ℝ) (m : Ω → Site d → ℝ)
        (cR : ℕ → Ω → Edge d → ℝ) (hc : ∀ ω e, 0 < c ω e),
        (∀ e, Measurable fun ω => c ω e) → (∀ x, Measurable fun ω => m ω x) →
        (∀ R e, Measurable fun ω => cR R ω e) → IsStationary τ c → (∀ ω x, 0 < m ω x) →
        (∀ R ω e, 0 < cR R ω e) → HypH1 d M μ c m cR → HypH2 d γ M μ c cR →
      ∃ D : ℝ, D ∈ Set.Icc M⁻¹ M ∧ ∀ L : ℕ, 2 ≤ L → ∀ z : Site d,
        ∫⁻ ω, ‖coarseA (c ω) z L (fun e _ => hc ω e) - D • (1 : Matrix (Fin d) (Fin d) ℝ)‖ₑ ∂μ +
            ∫⁻ ω, ‖coarseB (c ω) z L (fun e _ => hc ω e) -
              D⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)‖ₑ ∂μ ≤
          ENNReal.ofReal (C * (L : ℝ) ^ (-κ)) := by
  obtain ⟨κ, hκ, h⟩ := hprov
  refine ⟨κ, hκ, fun M hM => ?_⟩
  obtain ⟨C, hC⟩ := h M hM
  refine ⟨C, ?_⟩
  intro Ω _ μ _ τ c m cR hc hcm _ hcRm hst _ _ h1 h2
  obtain ⟨D, hD1, hD2, hrate⟩ := hC μ τ c hc m cR hcm hcRm hst h1 h2
  exact ⟨D, ⟨hD1, hD2⟩, hrate⟩

end LatticeHC

end
