import LatticeHC.Model
import LatticeHC.Support.AppendixA.RateFrozenProvider

/-!
# Proposition A.3 (`p:coarse`), frozen

The paper's label `p:coarse`: "Let `d ≥ 3`, `γ > 0` and `M ≥ 2`, and assume
(H1)–(H2). Then there exist `D ∈ [M⁻¹, M]`, `κ_*(d,γ) > 0` and `C(d,γ,M) < ∞` such that, for every
integer `L ≥ 2` and every lattice cube `□` of side `L`, the coarse-grained matrices of `c` satisfy
`E‖A_□ − D Id‖ + E‖B_□ − D⁻¹ Id‖ ≤ C L^{-κ_*}` (e:coarse-main)."

Transcription decisions:
* Constants: `κ_*` before `M`, `C` before the law, `D` after the law.
* The standing assumptions stated before (H1) (stationary `c`, positive `m`, positive `c_R`, all
  measurable) are binders; (H1) is `HypH1` verbatim, including its moment of `m`, which this
  proposition does not use (inhabited by `m ≡ 1`).
* `‖·‖` is the `ℓ²` operator norm (`Matrix.Norms.L2Operator`); the expectations are lower
  integrals of `‖·‖ₑ`. The cube `□ = z + {0,…,L}^d` ranges over every `z`.
-/

-- FROZEN-STATEMENT-BEGIN
open LatticeHC LatticeProb MeasureTheory in
open scoped Matrix.Norms.L2Operator in
theorem LatticeHC.Frozen.coarse_grained_rate {d : ℕ} (hd : 3 ≤ d) (γ : ℝ) (hγ : 0 < γ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ M : ℝ, 2 ≤ M → ∃ C : ℝ,
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (τ : LatticeAction d μ) (c : Ω → Edge d → ℝ) (m : Ω → Site d → ℝ)
        (cR : ℕ → Ω → Edge d → ℝ) (hc : ∀ ω e, 0 < c ω e),
        (∀ e, Measurable fun ω => c ω e) → (∀ x, Measurable fun ω => m ω x) →
        (∀ R e, Measurable fun ω => cR R ω e) → IsStationary τ c → (∀ ω x, 0 < m ω x) →
        (∀ R ω e, 0 < cR R ω e) → HypH1 d M μ c m cR → HypH2 d γ M μ c cR →
      ∃ D : ℝ, D ∈ Set.Icc M⁻¹ M ∧ ∀ L : ℕ, 2 ≤ L → ∀ z : Site d,
        ∫⁻ ω, ‖coarseA (c ω) z L (fun e _ => hc ω e) - D • (1 : Matrix (Fin d) (Fin d) ℝ)‖ₑ ∂μ +
            ∫⁻ ω, ‖coarseB (c ω) z L (fun e _ => hc ω e) -
              D⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)‖ₑ ∂μ ≤
          ENNReal.ofReal (C * (L : ℝ) ^ (-κ)) :=
-- FROZEN-STATEMENT-END
  by
    exact LatticeHC.coarse_grained_rate_frozen_provider hd γ hγ
