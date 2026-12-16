import LatticeHC.Support.AppendixA.RateProviders

/-!
# Scalar means from the identity-multiple form

Any `a, b` with `E A_{□_n} = a_n Id` and `E B_{□_n} = b_n Id` for a law of range `R` with constant
`M` satisfy `a_n, b_n ∈ [M⁻¹, M]`, `0 ≤ a_n − b_n^{-1} ≤ M`, and are antitone, since the `(0,0)`
entry determines them.
-/

open LatticeProb Matrix MeasureTheory

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- **The scalar means from the identity-multiple form are bounded and monotone**: for a law of
range `R` with constant `M`, any `a, b` with `E A_{□_n} = a_n Id` and `E B_{□_n} = b_n Id` satisfy
`a_n, b_n ∈ [M⁻¹, M]`, `0 ≤ a_n − b_n^{-1} ≤ M`, and are antitone: they are the means of
`finite_range_part_one`, since the `(0,0)` entry determines them. -/
theorem scalar_means_bounds_and_antitone_of_eq_mul_one (hd : 1 ≤ d) {M R : ℝ} (hM : 0 < M)
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (c : Ω → Edge d → ℝ) (hc : ∀ ω e, 0 < c ω e)
    (hcm : ∀ e, Measurable fun ω => c ω e) (h : IsFiniteRangeLaw d M R μ c) (a b : ℕ → ℝ)
    (hab : ∀ n i j, ∫ ω, triadicA c hc n ω i j ∂μ = a n * (1 : Matrix (Fin d) (Fin d) ℝ) i j ∧
      ∫ ω, triadicB c hc n ω i j ∂μ = b n * (1 : Matrix (Fin d) (Fin d) ℝ) i j) :
    (∀ n, M⁻¹ ≤ a n ∧ a n ≤ M ∧ M⁻¹ ≤ b n ∧ b n ≤ M ∧ 0 ≤ a n - (b n)⁻¹ ∧
        a n - (b n)⁻¹ ≤ M) ∧ Antitone a ∧ Antitone b := by
  obtain ⟨a', b', hprops, hant, hantb⟩ := AppA.finite_range_part_one hd hM μ c hc hcm h
  have hi : 0 < d := hd
  have ha : a = a' := by
    funext n
    have h1 := (hab n ⟨0, hi⟩ ⟨0, hi⟩).1
    have h2 := (hprops n).2.2.2.2.1 ⟨0, hi⟩ ⟨0, hi⟩
    rw [h1, Matrix.one_apply_eq, mul_one] at h2
    simpa using h2
  have hb : b = b' := by
    funext n
    have h1 := (hab n ⟨0, hi⟩ ⟨0, hi⟩).2
    have h2 := (hprops n).2.2.2.2.2.1 ⟨0, hi⟩ ⟨0, hi⟩
    rw [h1, Matrix.one_apply_eq, mul_one] at h2
    simpa using h2
  subst ha hb
  refine ⟨fun n => ?_, hant, hantb⟩
  obtain ⟨h1, h2, h3, h4, -, -, h7, h8⟩ := hprops n
  exact ⟨h1, h2, h3, h4, h7, h8⟩

end LatticeHC

end
