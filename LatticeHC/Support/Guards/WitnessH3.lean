import LatticeHC.Support.Guards.BoundedGreenForm
import LatticeHC.Support.Guards.BernoulliPositive

/-!
# The Green-form clause of (H3) for the two-point witness

With unit weights `m ≡ 1`, the first clause of (H3) asks that the Dirichlet Green form of every
deterministic source `a` supported in `U` be bounded in `L²` by `M 𝒦(a)`. For the two-point
witness this is deterministic: almost every field is at least `1/2` on every edge
(`bernoulliEdgeLaw_ae_half_le`), and for a field bounded below by `1/2` the deterministic estimate
`exists_dirichletForm_le_kernelForm` bounds the Green form by `2 C 𝒦(a)`. The `L²` norm of an
almost surely bounded function is the bound (`eLpNorm_le_of_ae_bound`), so the clause holds with
`M = 2 C`.
-/

namespace LatticeHC

open MeasureTheory LatticeProb

open scoped ENNReal

variable {d : ℕ}

noncomputable section

/-- **The first clause of (H3) for the two-point witness**: with unit weights, the Dirichlet Green
form is bounded in `L²` by `M 𝒦(a)` for a constant `M` depending only on `d`. -/
theorem bernoulli_hypH3_clause_one (hd : 3 ≤ d) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (U : Finset (Site d)) (a : Site d → ℝ),
      (∀ x, x ∉ U → a x = 0) →
      eLpNorm (fun ω : Edge d → ℝ => ∑ x ∈ U, ∑ z ∈ U,
          (1 : ℝ) * a x * dirichletGreen (fun e => ω e) U x z * ((1 : ℝ) * a z)) 2
        (bernoulliEdgeLaw d) ≤ ENNReal.ofReal (M * kernelForm U a) := by
  obtain ⟨C, hC, hbound⟩ := exists_dirichletForm_le_kernelForm (d := d) hd
  refine ⟨max 0 (2 * C), le_max_left _ _, fun U a ha => ?_⟩
  have hfun : (fun ω : Edge d → ℝ => ∑ x ∈ U, ∑ z ∈ U,
        (1 : ℝ) * a x * dirichletGreen (fun e => ω e) U x z * ((1 : ℝ) * a z)) =
      fun ω => ∑ x ∈ U, a x * (∑ z ∈ U, dirichletGreen (fun e => ω e) U x z * a z) := by
    funext ω
    simp only [one_mul]
    rw [sum_mul_dirichletGreen_mul_eq_sum_mul]
  rw [hfun]
  have hae : ∀ᵐ ω ∂(bernoulliEdgeLaw d),
      ‖∑ x ∈ U, a x * (∑ z ∈ U, dirichletGreen (fun e => ω e) U x z * a z)‖ ≤
        max 0 (2 * C) * kernelForm U a := by
    filter_upwards [bernoulliEdgeLaw_ae_half_le (d := d)] with ω hω
    have hpos : ∀ e, 0 < ω e := fun e => lt_of_lt_of_le (by norm_num) (hω e)
    have hDnn : 0 ≤ ∑ x ∈ U, a x *
        (∑ z ∈ U, dirichletGreen (fun e => ω e) U x z * a z) :=
      dirichletForm_nonneg (by omega) (fun e => ω e) hpos U a
    have hDle := hbound (fun e => ω e) hpos (2 : ℝ)⁻¹ (by norm_num) hω U a ha
    have hle : ∑ x ∈ U, a x * (∑ z ∈ U, dirichletGreen (fun e => ω e) U x z * a z) ≤
        max 0 (2 * C) * kernelForm U a := by
      calc ∑ x ∈ U, a x * (∑ z ∈ U, dirichletGreen (fun e => ω e) U x z * a z)
          ≤ ((2 : ℝ)⁻¹)⁻¹ * (C * kernelForm U a) := hDle
        _ = 2 * C * kernelForm U a := by ring
        _ ≤ max 0 (2 * C) * kernelForm U a := by
            have hK : 0 ≤ kernelForm U a := by
              unfold kernelForm
              exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
                mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by
                  have := euclidNorm_nonneg (x - y); linarith) _)
            have h2C : 2 * C ≤ max 0 (2 * C) := le_max_right _ _
            nlinarith
    rw [Real.norm_eq_abs, abs_of_nonneg hDnn]
    exact hle
  have := eLpNorm_le_of_ae_bound (μ := bernoulliEdgeLaw d) (p := 2) hae
  simpa using this

end

end LatticeHC
