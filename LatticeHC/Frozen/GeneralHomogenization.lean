import LatticeHC.Model
import LatticeHC.External.SchauderInterior
import LatticeHC.Support.GeneralProvider

/-!
# Theorem A.1 (`t:general`), frozen

The paper's label `t:general`, in the setting stated at the beginning of Appendix A:
"Let `d ≥ 3`, `γ > 0` and `M ≥ 2`, and assume (H1)–(H3). Then the effective conductivity
(e:corrector) of `c` is `A_* = D Id` for some `D ∈ [M⁻¹, M]`, and there exist an exponent
`θ(d,γ) ∈ (0, 1/2]` and `C(d,γ,M) < ∞` such that the following holds. For every integer `L ≥ 2`
and every real `f ∈ C_c^∞(Q)`, let `f_L(x) = f(x/L)`, let `u_L` vanish outside `U_L` and solve
`L² L_c u_L = m f_L` in `U_L`. Let `u = (−DΔ_Q)⁻¹ f`. Then
`(E L^{-d} Σ_{x∈U_L} m_x |u_L(x) − u(x/L)|²)^{1/2} ≤ C ‖f‖_{C³} L^{-θ/3}` (e:general-dirichlet) and
`E |L^{-(d+2)} (m f_L)ᵀ g_{U_L} (m f_L) − ∫_Q f (−DΔ_Q)⁻¹ f| ≤ C ‖f‖²_{C³} L^{-θ}`
(e:general-bracket)."

Transcription decisions:
* Constants: `θ` is bound after `γ` and before `M`; `C` after `M` and before the probability
  space, so both are uniform over laws, as `θ(d,γ)` and `C(d,γ,M)` say. `D` is bound after the law:
  it is `A_*` of that law.
* The standing assumptions stated before (H1) are binders: `c` stationary for a measure-preserving action
  `τ` (`IsStationary`), `c`, `m`, every `c_R` positive (pointwise) and measurable. (H1)–(H3) are the
  literal displays `HypH1`, `HypH2`, `HypH3`.
* `A_* = D Id` asserts the integrability `E c_{0,e_j} < ∞` under which (e:corrector) is defined,
  as an existential over that proof; the value does not depend on it.
* `u_L` is quantified over every function vanishing off `U_L` and solving the equation; for
  positive conductances it exists and is unique, so the quantification is not vacuous.
* `u = (−DΔ_Q)⁻¹ f` is `dirichletInverse D f`; `∫_Q f(−DΔ_Q)⁻¹f` is `dirichletForm D f`;
  `‖f‖_{C³}` is `c3Norm f`. The expectations are lower integrals of nonnegative quantities.
* The interior Schauder estimate, which the paper cites in Step 2 of the proof, is the explicit
  hypothesis `hSch`. `LatticeHC.schauderInterior` proves it.
-/

-- FROZEN-STATEMENT-BEGIN
open LatticeHC LatticeProb MeasureTheory in
theorem LatticeHC.Frozen.general_homogenization {d : ℕ} (hd : 3 ≤ d)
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
            ENNReal.ofReal (C * c3Norm f ^ 2 * (L : ℝ) ^ (-θ)) :=
-- FROZEN-STATEMENT-END
  by
    exact LatticeHC.general_homogenization_provider hd hSch γ hγ
