import LatticeHC.Support.Guards.WitnessH3
import LatticeHC.Support.Guards.BernoulliFiniteRange
import LatticeHC.Support.Guards.MomentArith
import LatticeHC.Support.Guards.UnitWeight

/-!
# The two-point witness satisfies (H1)–(H3)

The capstone of the non-degeneracy guard: the i.i.d. two-point conductance field with unit weights
and `c_R := c` satisfies (H1), (H2) and (H3) with a single constant `M` depending only on `d` and
`γ`. (H1) and (H2) are elementary for a bounded i.i.d. field; (H3) is `bernoulli_hypH3_clause_one`
for its first clause and the unit-weight algebra of `UnitWeight.lean` for its second.
-/

namespace LatticeHC

open MeasureTheory LatticeProb

open scoped ENNReal

variable {d : ℕ}

noncomputable section

/-- `FiniteRange` is monotone in the range. -/
theorem finiteRange_mono {r r' : ℝ} (hrr : r ≤ r') {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {c : Ω → Edge d → ℝ} (h : FiniteRange r μ c) : FiniteRange r' μ c :=
  fun n E hE => h n E fun k l hkl e he e' he' x hx y hy =>
    lt_of_le_of_lt hrr (hE k l hkl e he e' he' x hx y hy)

/-- (H1) for the two-point witness, for every `M ≥ 8`. -/
theorem bernoulli_hypH1 {M : ℝ} (hM : 8 ≤ M) :
    HypH1 d M (bernoulliEdgeLaw d) (fun ω e => ω e) (fun _ _ => (1 : ℝ))
      (fun _ ω e => ω e) := by
  have hmap : (bernoulliEdgeLaw d).map (fun (ω : Edge d → ℝ) (e : Edge d) => ω e) =
      bernoulliEdgeLaw d := map_coord_bernoulliEdgeLaw
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _
    rw [hmap]
    exact bernoulliEdgeLaw_isEdgeShiftStationary
  · rw [hmap]
    exact bernoulliEdgeLaw_isPointSymmetric
  · intro R _
    rw [hmap]
    exact bernoulliEdgeLaw_isPointSymmetric
  · intro e x R _
    have hP2 : (2 : ℝ) ≤ momentExp d := le_trans (by norm_num) (le_momentExp d)
    have hP0 : (0 : ℝ) ≤ momentExp d := le_trans (by norm_num) hP2
    have hcongr : (fun ω : Edge d → ℝ => ENNReal.ofReal (ω e) ^ momentExp d +
        ENNReal.ofReal (ω e) ^ (-momentExp d) + ENNReal.ofReal (ω e) ^ momentExp d +
        ENNReal.ofReal (ω e) ^ (-momentExp d) + ENNReal.ofReal (1 : ℝ) ^ momentExp d) =
      fun ω => 2 * (ENNReal.ofReal (ω e) ^ momentExp d +
        ENNReal.ofReal (ω e) ^ (-momentExp d)) + 1 := by
      funext ω
      rw [ENNReal.ofReal_one, ENNReal.one_rpow, two_mul]
      abel
    rw [hcongr]
    have hA := lintegral_bernoulliEdgeLaw_moment_le_four (d := d) e
    have hcomp : Measurable fun ω : Edge d → ℝ =>
        ENNReal.ofReal (ω e) ^ momentExp d + ENNReal.ofReal (ω e) ^ (-momentExp d) := by
      have hF : Measurable fun t : ℝ =>
          ENNReal.ofReal t ^ momentExp d + ENNReal.ofReal t ^ (-momentExp d) := by fun_prop
      exact hF.comp (measurable_pi_apply e)
    have hmeas : Measurable fun ω : Edge d → ℝ =>
        2 * (ENNReal.ofReal (ω e) ^ momentExp d + ENNReal.ofReal (ω e) ^ (-momentExp d)) :=
      hcomp.const_mul 2
    calc ∫⁻ ω, (2 * (ENNReal.ofReal (ω e) ^ momentExp d +
            ENNReal.ofReal (ω e) ^ (-momentExp d)) + 1) ∂(bernoulliEdgeLaw d)
        = 2 * (∫⁻ ω, ENNReal.ofReal (ω e) ^ momentExp d +
            ENNReal.ofReal (ω e) ^ (-momentExp d) ∂(bernoulliEdgeLaw d)) + 1 := by
          rw [lintegral_add_left hmeas (fun _ => (1 : ℝ≥0∞)), lintegral_const_mul 2 hcomp,
            lintegral_const, measure_univ, mul_one]
      _ ≤ 2 * (4 : ℝ≥0∞) ^ momentExp d + 1 := by gcongr
      _ ≤ (8 : ℝ≥0∞) ^ momentExp d :=
          two_mul_four_rpow_add_one_le_eight_rpow hP2
      _ ≤ ENNReal.ofReal M ^ momentExp d := by
          have h8M : (8 : ℝ≥0∞) ≤ ENNReal.ofReal M := by
            calc (8 : ℝ≥0∞) = ENNReal.ofReal (8 : ℝ) := by norm_num
              _ ≤ ENNReal.ofReal M := ENNReal.ofReal_le_ofReal hM
          exact ENNReal.rpow_le_rpow h8M hP0

/-- (H2) for the two-point witness with `c_R := c`, for every `M ≥ 8`. -/
theorem bernoulli_hypH2 {M : ℝ} (hM : 8 ≤ M) (γ : ℝ) :
    HypH2 d γ M (bernoulliEdgeLaw d) (fun ω e => ω e) (fun _ ω e => ω e) := by
  intro R hR
  refine ⟨?_, fun e => ?_⟩
  · have hR0 : (0 : ℝ) ≤ M * R := by positivity
    exact finiteRange_mono hR0 bernoulliEdgeLaw_finiteRange
  · have hratio : (fun ω : Edge d → ℝ => ω e / ω e - 1) =ᵐ[bernoulliEdgeLaw d]
        fun _ => (0 : ℝ) := by
      filter_upwards [bernoulliEdgeLaw_ae_pos (d := d)] with ω hω
      rw [div_self (ne_of_gt (hω e)), sub_self]
    rw [eLpNorm_congr_ae hratio]
    simp only [eLpNorm_zero']
    simp

/-- **The two-point witness satisfies (H1)–(H3)** with one constant `M` depending only on `d` and
`γ`: this exhibits a non-degenerate law in the hypothesis family of `t:general`. (Positivity
holds almost surely, not pointwise on the full product space; the pointwise binder `hc` of the
frozen theorem is met on the positive configurations, a measurable set of full measure.) -/
theorem bernoulli_hypotheses (hd : 3 ≤ d) (γ : ℝ) (_hγ : 0 < γ) :
    ∃ M : ℝ, 2 ≤ M ∧
      HypH1 d M (bernoulliEdgeLaw d) (fun ω e => ω e) (fun _ _ => (1 : ℝ))
        (fun _ ω e => ω e) ∧
      HypH2 d γ M (bernoulliEdgeLaw d) (fun ω e => ω e) (fun _ ω e => ω e) ∧
      HypH3 d M (bernoulliEdgeLaw d) (fun ω e => ω e) (fun _ _ => (1 : ℝ)) := by
  obtain ⟨M₃, hM₃0, hH3⟩ := bernoulli_hypH3_clause_one hd
  refine ⟨max 8 (max M₃ 0), le_trans (by norm_num) (le_max_left _ _), ?_, ?_, ?_⟩
  · exact bernoulli_hypH1 (le_max_left _ _)
  · exact bernoulli_hypH2 (le_max_left _ _) γ
  · refine ⟨fun x => integral_one_eq_one (bernoulliEdgeLaw d), fun U a ha => ⟨?_, ?_⟩⟩
    · have hM3le : M₃ ≤ max 8 (max M₃ 0) :=
        le_trans (le_max_left _ _) (le_max_right _ _)
      have hK : 0 ≤ kernelForm U a := by
        unfold kernelForm
        exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
          mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by
            have := euclidNorm_nonneg (x - y); linarith) _)
      exact (hH3 U a ha).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hM3le hK))
    · exact hypH3_weight_one_fluct (bernoulliEdgeLaw d) (by positivity) U a

end

end LatticeHC
