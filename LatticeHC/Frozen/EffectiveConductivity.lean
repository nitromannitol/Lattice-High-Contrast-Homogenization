import LatticeHC.Model
import LatticeHC.Support.AppendixA.EffectiveConductivityProvider

/-!
# Lemma A.4 (`l:diffusivity`), frozen

The paper's label `l:diffusivity`: "Under the hypotheses of Proposition `p:coarse`, the
effective conductivity (e:corrector) of `c` is `A_* = D Id`, with `D` as in Proposition `p:coarse`."

Transcription decisions:
* "`D` as in `p:coarse`" is read as every `D ∈ [M⁻¹, M]` satisfying (e:coarse-main) for some
  `κ > 0` and `C`. Such a `D` is unique, and the proof uses only that conclusion.
* The hypotheses of `p:coarse` are binders exactly as in `LatticeHC.Frozen.coarse_grained_rate`.
* `A_* = D Id` asserts the integrability `E c_{0,e_j} < ∞` under which (e:corrector) is defined.
-/

-- FROZEN-STATEMENT-BEGIN
open LatticeHC LatticeProb MeasureTheory in
open scoped Matrix.Norms.L2Operator in
theorem LatticeHC.Frozen.effective_conductivity {d : ℕ} (hd : 3 ≤ d) (γ : ℝ) (hγ : 0 < γ)
    (M : ℝ) (hM : 2 ≤ M) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (τ : LatticeAction d μ) (c : Ω → Edge d → ℝ) (m : Ω → Site d → ℝ)
    (cR : ℕ → Ω → Edge d → ℝ) (hc : ∀ ω e, 0 < c ω e) (hcm : ∀ e, Measurable fun ω => c ω e)
    (hmm : ∀ x, Measurable fun ω => m ω x) (hcRm : ∀ R e, Measurable fun ω => cR R ω e)
    (hst : IsStationary τ c) (hm : ∀ ω x, 0 < m ω x) (hcR : ∀ R ω e, 0 < cR R ω e)
    (h1 : HypH1 d M μ c m cR) (h2 : HypH2 d γ M μ c cR) (D : ℝ) (hD : D ∈ Set.Icc M⁻¹ M)
    (κ C : ℝ) (hκ : 0 < κ)
    (hrate : ∀ L : ℕ, 2 ≤ L → ∀ z : Site d,
      ∫⁻ ω, ‖coarseA (c ω) z L (fun e _ => hc ω e) - D • (1 : Matrix (Fin d) (Fin d) ℝ)‖ₑ ∂μ +
          ∫⁻ ω, ‖coarseB (c ω) z L (fun e _ => hc ω e) -
            D⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)‖ₑ ∂μ ≤
        ENNReal.ofReal (C * (L : ℝ) ^ (-κ))) :
    ∃ hint : ∀ j, Integrable (fun ω => c ω (0, j)) μ,
      effConductivity τ c hcm hint = D • (1 : Matrix (Fin d) (Fin d) ℝ) :=
-- FROZEN-STATEMENT-END
  by
    exact LatticeHC.effective_conductivity_of_coarse_rate hd γ hγ M hM μ τ c m cR hc hcm hmm hcRm
      hst hm hcR h1 h2 D hD κ C hκ hrate
