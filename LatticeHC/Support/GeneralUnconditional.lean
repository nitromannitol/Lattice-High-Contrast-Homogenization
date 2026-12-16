import LatticeHC.Support.GeneralProviderOf
import LatticeHC.Support.TwoScale.ContinuumC2Free
import LatticeHC.Support.TwoScale.ContinuumC4Free
import LatticeHC.Frozen.GeneralHomogenization

/-!
# The general homogenization theorem without the interior Schauder estimate

The two bounds on the Dirichlet inverse that the two-scale expansion consumes follow from the
heat-semigroup Hessian bound (`exists_norm_iteratedFDeriv_dirichletInverse_le_two_free` and
`exists_abs_fourth_deriv_dirichletInverse_le_free`), so `DirichletInverseBounds d` holds for
every `d ≥ 1`. Feeding it to `general_homogenization_provider_of` gives the statement of
`LatticeHC.Frozen.general_homogenization` with its hypothesis
`hSch : LatticeHC.External.SchauderInterior d` removed.
-/

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- The two Dirichlet-inverse bounds of the two-scale expansion hold without the interior Schauder
estimate, by the heat-semigroup Hessian bound. -/
theorem dirichletInverseBounds_free (hd : 1 ≤ d) : DirichletInverseBounds d :=
  ⟨exists_norm_iteratedFDeriv_dirichletInverse_le_two_free hd,
    exists_abs_fourth_deriv_dirichletInverse_le_free hd⟩

end LatticeHC

open LatticeHC LatticeProb MeasureTheory in
/-- **The general homogenization theorem without the Schauder hypothesis.** The statement is that of
`LatticeHC.Frozen.general_homogenization` with its hypothesis
`hSch : LatticeHC.External.SchauderInterior d` removed; the conclusion is unchanged. -/
theorem LatticeHC.general_homogenization_unconditional {d : ℕ} (hd : 3 ≤ d) (γ : ℝ) (hγ : 0 < γ) :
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
  exact LatticeHC.general_homogenization_provider_of hd
    (LatticeHC.dirichletInverseBounds_free (by omega)) γ hγ

universe u

/-- Consistency check: specialising the unconditional theorem to any `hSch` gives exactly the type
of `LatticeHC.Frozen.general_homogenization`. -/
example : type_of% @LatticeHC.Frozen.general_homogenization.{u} :=
  fun {_} hd _ γ hγ => LatticeHC.general_homogenization_unconditional hd γ hγ

end
