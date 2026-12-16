import LatticeHC.Frozen.GeneralHomogenization
import LatticeHC.Frozen.CoarseGrainedRate
import LatticeHC.Frozen.EffectiveConductivity
import LatticeHC.Support.Guards.WitnessHypotheses
import LatticeHC.Support.Guards.BernoulliFiniteRange
import LatticeHC.Support.Guards.HypothesesAeTransfer
import LatticeHC.Support.Guards.ShiftAction
import LatticeHC.Support.Guards.PositiveModification

/-!
# The frozen anchors fire on the two-point witness

The frozen anchors `t:general` (`LatticeHC.Frozen.general_homogenization`), `p:coarse`
(`LatticeHC.Frozen.coarse_grained_rate`) and `l:diffusivity`
(`LatticeHC.Frozen.effective_conductivity`) fire on the non-degenerate two-point witness: the i.i.d.
conductance field with the fair two-point law on `{2, 1/2}` (`bernoulliEdgeLaw d`), in its
pointwise-positive representative `witnessField d`, with unit weights `m ≡ 1`, the approximations
`c_R := witnessField d`, and the shift action. Every binder of each frozen statement is discharged
and the full conclusion is obtained.

In particular `t:general` is instantiated at a non-degenerate law. The theorem
`bernoulli_hypotheses` gives (H1)–(H3) for the coordinate field, which is positive only almost
surely; here (H1)–(H3) and stationarity are transferred to `witnessField d` along the almost sure
equality `witnessField_ae_eq`, and the positivity and measurability binders hold by construction.
-/

namespace LatticeHC

open MeasureTheory LatticeProb

open scoped ENNReal Matrix.Norms.L2Operator

variable {d : ℕ}

/-- The shift action of `ℤ^d` on the product space of the two-point witness. -/
noncomputable def witnessAction (d : ℕ) : LatticeAction d (bernoulliEdgeLaw d) :=
  shiftAction (bernoulliEdgeLaw d) bernoulliEdgeLaw_isEdgeShiftStationary

/-- The witness field is stationary for the shift action: the coordinate field is, and the two
agree almost surely. -/
theorem witnessField_isStationary (d : ℕ) : IsStationary (witnessAction d) (witnessField d) :=
  isStationary_of_ae_eq _ (witnessField_ae_eq d)
    (isStationary_coord_shiftAction (bernoulliEdgeLaw d) bernoulliEdgeLaw_isEdgeShiftStationary)

/-- The witness field, with unit weights and `c_R := c`, satisfies (H1)–(H3) for one constant `M`
depending only on `d` and `γ`: transfer of `bernoulli_hypotheses` along the almost sure equality
of the witness field with the coordinate field. -/
theorem witnessField_hypotheses (hd : 3 ≤ d) (γ : ℝ) (hγ : 0 < γ) :
    ∃ M : ℝ, 2 ≤ M ∧
      HypH1 d M (bernoulliEdgeLaw d) (witnessField d) (fun _ _ => (1 : ℝ))
        (fun _ => witnessField d) ∧
      HypH2 d γ M (bernoulliEdgeLaw d) (witnessField d) (fun _ => witnessField d) ∧
      HypH3 d M (bernoulliEdgeLaw d) (witnessField d) (fun _ _ => (1 : ℝ)) := by
  obtain ⟨M, hM, hH1, hH2, hH3⟩ := bernoulli_hypotheses hd γ hγ
  have hae : ∀ᵐ ω ∂(bernoulliEdgeLaw d),
      witnessField d ω = (fun (ω : Edge d → ℝ) (e : Edge d) => ω e) ω := witnessField_ae_eq d
  exact ⟨M, hM, hypH1_of_ae_eq hae (fun _ => hae) hH1, hypH2_of_ae_eq hae (fun _ => hae) hH2,
    hypH3_of_ae_eq hae hH3⟩

/-- **`p:coarse` fires on the two-point witness.** Every binder of
`LatticeHC.Frozen.coarse_grained_rate` is discharged at the witness field with unit weights and
`c_R := c`, and its conclusion, the coarse-graining rate (e:coarse-main), is obtained. -/
theorem frozen_coarse_fires_on_two_point_law (hd : 3 ≤ d) (γ : ℝ) (hγ : 0 < γ) :
    ∃ M : ℝ, 2 ≤ M ∧ ∃ κ : ℝ, 0 < κ ∧ ∃ C D : ℝ, D ∈ Set.Icc M⁻¹ M ∧
      ∀ L : ℕ, 2 ≤ L → ∀ z : Site d,
        ∫⁻ ω, ‖coarseA (witnessField d ω) z L (fun e _ => witnessField_pos d ω e) -
            D • (1 : Matrix (Fin d) (Fin d) ℝ)‖ₑ ∂(bernoulliEdgeLaw d) +
          ∫⁻ ω, ‖coarseB (witnessField d ω) z L (fun e _ => witnessField_pos d ω e) -
            D⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)‖ₑ ∂(bernoulliEdgeLaw d) ≤
          ENNReal.ofReal (C * (L : ℝ) ^ (-κ)) := by
  obtain ⟨M, hM, hH1, hH2, -⟩ := witnessField_hypotheses hd γ hγ
  obtain ⟨κ, hκ, hrest⟩ := LatticeHC.Frozen.coarse_grained_rate hd γ hγ
  obtain ⟨C, hC⟩ := hrest M hM
  obtain ⟨D, hD, hrate⟩ := hC (bernoulliEdgeLaw d) (witnessAction d) (witnessField d)
    (fun _ _ => (1 : ℝ)) (fun _ => witnessField d) (witnessField_pos d) (measurable_witnessField d)
    (fun _ => measurable_const) (fun _ e => measurable_witnessField d e)
    (witnessField_isStationary d) (fun _ _ => one_pos) (fun _ ω e => witnessField_pos d ω e)
    hH1 hH2
  exact ⟨M, hM, κ, hκ, C, D, hD, hrate⟩

/-- **`l:diffusivity` fires on the two-point witness**: its effective conductivity is `D • Id`
with `D` the coarse-graining limit. -/
theorem frozen_diffusivity_fires_on_two_point_law (hd : 3 ≤ d) (γ : ℝ) (hγ : 0 < γ) :
    ∃ M : ℝ, 2 ≤ M ∧ ∃ D : ℝ, D ∈ Set.Icc M⁻¹ M ∧
      ∃ hint : ∀ j, Integrable (fun ω => witnessField d ω (0, j)) (bernoulliEdgeLaw d),
        effConductivity (witnessAction d) (witnessField d) (measurable_witnessField d) hint =
          D • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  obtain ⟨M, hM, hH1, hH2, -⟩ := witnessField_hypotheses hd γ hγ
  obtain ⟨κ, hκ, hrest⟩ := LatticeHC.Frozen.coarse_grained_rate hd γ hγ
  obtain ⟨C, hC⟩ := hrest M hM
  obtain ⟨D, hD, hrate⟩ := hC (bernoulliEdgeLaw d) (witnessAction d) (witnessField d)
    (fun _ _ => (1 : ℝ)) (fun _ => witnessField d) (witnessField_pos d) (measurable_witnessField d)
    (fun _ => measurable_const) (fun _ e => measurable_witnessField d e)
    (witnessField_isStationary d) (fun _ _ => one_pos) (fun _ ω e => witnessField_pos d ω e)
    hH1 hH2
  exact ⟨M, hM, D, hD, LatticeHC.Frozen.effective_conductivity hd γ hγ M hM (bernoulliEdgeLaw d)
    (witnessAction d) (witnessField d) (fun _ _ => (1 : ℝ)) (fun _ => witnessField d)
    (witnessField_pos d) (measurable_witnessField d) (fun _ => measurable_const)
    (fun _ e => measurable_witnessField d e) (witnessField_isStationary d) (fun _ _ => one_pos)
    (fun _ ω e => witnessField_pos d ω e) hH1 hH2 D hD κ C hκ hrate⟩

/-- **`t:general` fires on the two-point witness**: every binder of the frozen theorem is
discharged and its full conclusion is obtained. -/
theorem frozen_general_fires_on_two_point_law (hd : 3 ≤ d)
    (hSch : LatticeHC.External.SchauderInterior d) (γ : ℝ) (hγ : 0 < γ) :
    ∃ M : ℝ, 2 ≤ M ∧ ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 2 ∧ ∃ C D : ℝ, D ∈ Set.Icc M⁻¹ M ∧
      (∃ hint : ∀ j, Integrable (fun ω => witnessField d ω (0, j)) (bernoulliEdgeLaw d),
        effConductivity (witnessAction d) (witnessField d) (measurable_witnessField d) hint =
          D • (1 : Matrix (Fin d) (Fin d) ℝ)) ∧
      ∀ L : ℕ, 2 ≤ L → ∀ f : Euc d → ℝ, Sobolev.IsTestFn (unitCube d) f →
        ∀ uL : (Edge d → ℝ) → Site d → ℝ, (∀ ω x, x ∉ openBox d L → uL ω x = 0) →
          (∀ ω, ∀ x ∈ openBox d L, (L : ℝ) ^ 2 * condLaplacian (witnessField d ω) (uL ω) x =
              (1 : ℝ) * f ((L : ℝ)⁻¹ • toEuc x)) →
          (∫⁻ ω, ENNReal.ofReal ((L : ℝ) ^ (-(d : ℝ)) * ∑ x ∈ openBox d L,
              (1 : ℝ) * (uL ω x - dirichletInverse D f ((L : ℝ)⁻¹ • toEuc x)) ^ 2)
                ∂(bernoulliEdgeLaw d)) ^ (1 / 2 : ℝ) ≤
              ENNReal.ofReal (C * c3Norm f * (L : ℝ) ^ (-(θ / 3))) ∧
          ∫⁻ ω, ‖(L : ℝ) ^ (-((d : ℝ) + 2)) * ∑ x ∈ openBox d L, ∑ z ∈ openBox d L,
                (1 : ℝ) * f ((L : ℝ)⁻¹ • toEuc x) *
                  dirichletGreen (witnessField d ω) (openBox d L) x z *
                  ((1 : ℝ) * f ((L : ℝ)⁻¹ • toEuc z)) - dirichletForm D f‖ₑ ∂(bernoulliEdgeLaw d) ≤
            ENNReal.ofReal (C * c3Norm f ^ 2 * (L : ℝ) ^ (-θ)) := by
  obtain ⟨M, hM, hH1, hH2, hH3⟩ := witnessField_hypotheses hd γ hγ
  obtain ⟨θ, hθ, hθ2, hrest⟩ := LatticeHC.Frozen.general_homogenization hd hSch γ hγ
  obtain ⟨C, hC⟩ := hrest M hM
  obtain ⟨D, hD, hA, hrate⟩ := hC (bernoulliEdgeLaw d) (witnessAction d) (witnessField d)
    (fun _ _ => (1 : ℝ)) (fun _ => witnessField d) (measurable_witnessField d)
    (fun _ => measurable_const) (fun _ e => measurable_witnessField d e)
    (witnessField_isStationary d) (witnessField_pos d) (fun _ _ => one_pos)
    (fun _ ω e => witnessField_pos d ω e) hH1 hH2 hH3
  exact ⟨M, hM, θ, hθ, hθ2, C, D, hD, hA, hrate⟩

end LatticeHC
