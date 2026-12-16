import Mathlib
import LatticeHC.Frozen.GeneralHomogenization
import LatticeHCAudit.GeneralHomogenization.SolutionBasic
import LatticeHCAudit.Support.GeneralHomogenizationBridge

/-!
# Solution: `GeneralHomogenization` (general homogenization)

The challenge module `LatticeHCAudit/GeneralHomogenization/Challenge.lean` imports only Mathlib
and states `general_homogenization` with one intentional `sorry`.  This solution imports the
repository `LatticeHC` together with `LatticeHCAudit.GeneralHomogenization.SolutionBasic`, a
verbatim copy of the challenge's statement vocabulary, and proves the byte-identical statement
from `LatticeHC.Frozen.general_homogenization` (`LatticeHC/Frozen/GeneralHomogenization.lean`)
through the bridge in `LatticeHCAudit/Support/GeneralHomogenizationBridge.lean`.

The transport is definitional.  The audit vocabulary is a token-for-token copy of the
repository's, so each hypothesis of the challenge is definitionally the library's and the
conclusion of the library theorem is definitionally the goal.  The one structure that carries
data, the measure-preserving action `LatticeAction`, is converted to the repository's by
`toRepo`; the library theorem is applied to `toRepo τ`, and `effConductivity` of the challenge
at `τ` is `effConductivity` of the library at `toRepo τ` by `rfl`.
-/

namespace LatticeHC
namespace StatementAudit
namespace GeneralHomogenization

open LatticeHCAudit.Support.GeneralHomogenizationBridge

open MeasureTheory in
/-- **General homogenization** (Theorem A.1, `t:general`): for `d ≥ 3` and
`γ > 0`, under the interior Schauder estimate `hSch`, there is `θ ∈ (0, 1/2]` such that for every
`M ≥ 2` there is `C` such that, for every probability space with a measure-preserving action of
`ℤ^d` and all stationary positive conductances `c`, positive weights `m` and positive
approximations `c_R` satisfying (H1)–(H3), the effective conductivity is `A_* = D Id` with
`D ∈ [M⁻¹, M]`, and for every `L ≥ 2`, every test function `f ∈ C_c^∞(Q)` and every `u_L`
vanishing off `U_L` with `L² L_c u_L = m f_L` in `U_L`,
`(E L^{-d} Σ_{x∈U_L} m_x |u_L(x) − u(x/L)|²)^{1/2} ≤ C ‖f‖_{C³} L^{-θ/3}` and
`E |L^{-(d+2)} (m f_L)ᵀ g_{U_L} (m f_L) − ∫_Q f (−DΔ_Q)⁻¹ f| ≤ C ‖f‖²_{C³} L^{-θ}`,
where `u = (−DΔ_Q)⁻¹ f`. -/
theorem general_homogenization {d : ℕ} (hd : 3 ≤ d)
    (hSch : SchauderInterior d) (γ : ℝ) (hγ : 0 < γ) :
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
  obtain ⟨θ, hθ0, hθ1, hθ⟩ := _root_.LatticeHC.Frozen.general_homogenization hd hSch γ hγ
  refine ⟨θ, hθ0, hθ1, fun M hM => ?_⟩
  obtain ⟨C, hC⟩ := hθ M hM
  refine ⟨C, ?_⟩
  intro Ω _ μ _ τ c m cR hcm hmm hcRm hst hc hm hcR h1 h2 h3
  exact hC μ (toRepo τ) c m cR hcm hmm hcRm hst hc hm hcR h1 h2 h3

end GeneralHomogenization
end StatementAudit
end LatticeHC
