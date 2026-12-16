import LatticeHC.Model.Hypotheses

/-!
# The unit weights and the constant approximation make three clauses trivial

For the non-vacuity witness of the hypotheses (H1)–(H3) we take the unit weights `m ≡ 1` and the
approximating fields `c_R := c`. Three clauses then reduce to elementary facts, which this file
isolates as standalone lemmas:

* `integral_one_eq_one`: the integral of the constant `1` against a probability measure is `1`.
  The mean clause of (H3), `∀ x, ∫ ω, m ω x ∂μ = 1`, is this lemma at the weights `m ≡ 1` and
  each `x`; a separate statement indexed by `x` would be this lemma with an unused binder, so it
  is not stated.
* `eLpNorm_sum_weight_one_eq_zero`: the fluctuation `Σ_x a_x (1 - 1)` of the unit weights has
  vanishing `eLpNorm`, for every exponent.
* `eLpNorm_ratio_self_eq_zero`: the ratio `c_e / c_e - 1` of a nowhere-vanishing conductance with
  itself has vanishing `eLpNorm`, for every exponent. This is the clause of (H2) for `c_R := c`.

The payoff is `hypH3_weight_one_fluct`, the fluctuation clause of (H3) at the unit weights,
`‖Σ_x a_x (m_x - 1)‖_4 ≤ M 𝒦(a)^{1/2}`, stated with the application `(fun ω x => 1) ω x`
exactly as it occurs in `HypH3` when `m := fun ω x => 1`.
-/

namespace LatticeHC

open MeasureTheory LatticeProb

variable {d : ℕ}

noncomputable section

/-- The integral of the constant `1` against a probability measure is `1`. -/
theorem integral_one_eq_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] : ∫ _ω, (1 : ℝ) ∂μ = 1 := by
  simp

/-- The fluctuation `Σ_x a_x (1 - 1)` of the unit weights vanishes identically, so its `eLpNorm`
vanishes for every exponent. -/
theorem eLpNorm_sum_weight_one_eq_zero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (U : Finset (Site d)) (a : Site d → ℝ) (q : ENNReal) :
    eLpNorm (fun _ω : Ω => ∑ x ∈ U, a x * ((1 : ℝ) - 1)) q μ = 0 := by
  have h : (fun _ω : Ω => ∑ x ∈ U, a x * ((1 : ℝ) - 1)) = fun _ω : Ω => (0 : ℝ) := by
    funext _ω
    simp
  rw [h]
  exact eLpNorm_zero'

/-- The ratio `c_e / c_e - 1` of a nowhere-vanishing conductance with itself vanishes
identically, so its `eLpNorm` vanishes for every exponent. -/
theorem eLpNorm_ratio_self_eq_zero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (c : Ω → Edge d → ℝ) (hc : ∀ (ω : Ω) (e : Edge d), c ω e ≠ 0) (e : Edge d)
    (q : ENNReal) :
    eLpNorm (fun ω => c ω e / c ω e - 1) q μ = 0 := by
  have h : (fun ω => c ω e / c ω e - 1) = fun _ω : Ω => (0 : ℝ) := by
    funext ω
    rw [div_self (hc ω e), sub_self]
  rw [h]
  exact eLpNorm_zero'

/-- The fluctuation clause of (H3) at the unit weights `m ≡ 1`:
`‖Σ_x a_x (m_x - 1)‖_4 ≤ M 𝒦(a)^{1/2}`. The left side is zero by
`eLpNorm_sum_weight_one_eq_zero`. The sign hypothesis `0 ≤ M` is not needed, since the right side
lies in `ℝ≥0∞`; it is kept, as the unused binder `_hM`, so that the signature applies positionally
like the clause of `HypH3`. -/
theorem hypH3_weight_one_fluct {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {M : ℝ}
    (_hM : 0 ≤ M) (U : Finset (Site d)) (a : Site d → ℝ) :
    eLpNorm (fun ω => ∑ x ∈ U, a x * ((fun (_ : Ω) (_ : Site d) => (1 : ℝ)) ω x - 1)) 4 μ ≤
      ENNReal.ofReal (M * Real.sqrt (kernelForm U a)) := by
  have h := eLpNorm_sum_weight_one_eq_zero μ U a 4
  exact h.le.trans zero_le

end

end LatticeHC
