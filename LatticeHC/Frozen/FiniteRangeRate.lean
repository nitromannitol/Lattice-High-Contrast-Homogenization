import LatticeHC.Model
import LatticeHC.Support.AppendixA.RateFrozenProvider

/-!
# Proposition A.2 (`p:finite-range`), frozen

The paper's label `p:finite-range`: "Let `d ≥ 2`, `M ≥ 2`, and `R ≥ 0`. Let
`P = 64(d+1)`. Let `c` be a field of positive conductances on the edges of `ℤ^d` whose law is
invariant under the translations, the coordinate permutations and the reflections of `ℤ^d`, such
that the restrictions of `c` to finitely many sets of edges whose endpoints are at pairwise `ℓ^∞`
distance greater than `R` are independent, and `sup_e (E[c_e^P + c_e^{-P}])^{1/P} ≤ M`
(e:FR-moments). Then (i) for every `n ≥ 0`, there exist `a_n, b_n ∈ [M⁻¹, M]` such that
`E A_{□_n} = a_n Id` and `E B_{□_n} = b_n Id`. They decrease in `n`, and the gap
`δ_n = a_n − b_n⁻¹` satisfies `0 ≤ δ_n ≤ M`. (ii) There exist `κ_d = κ(d) ∈ (0,1)`, `C(d) < ∞` and
`C(d,M) < ∞` such that, for every `n ≥ r_R = ⌈log₃(C(d)(R+1))⌉`, `δ_n ≤ C(d,M) 3^{-κ_d(n − r_R)}`."

Transcription decisions:
* Constants: `κ_d` and `C(d)` (here `C₁`) before `M`; `C(d,M)` (here `C₂`) before `R` and the law.
* The hypotheses on the law are `IsFiniteRangeLaw d M R μ c`; positivity is pointwise and the
  field is measurable.
* `a_n`, `b_n` are chosen after the law; the means are entrywise Bochner integrals, which cannot be
  met by junk because `a_n ≥ M⁻¹ > 0`.
* `r_R` is a natural number (`Nat.ceil`); for `C(d)(R+1) ≥ 1` this is the paper's ceiling.
-/

-- FROZEN-STATEMENT-BEGIN
open LatticeHC LatticeProb MeasureTheory in
theorem LatticeHC.Frozen.finite_range_rate {d : ℕ} (hd : 2 ≤ d) :
    ∃ κ C₁ : ℝ, 0 < κ ∧ κ < 1 ∧ ∀ M : ℝ, 2 ≤ M → ∃ C₂ : ℝ, ∀ R : ℝ, 0 ≤ R →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (c : Ω → Edge d → ℝ) (hc : ∀ ω e, 0 < c ω e), (∀ e, Measurable fun ω => c ω e) →
        IsFiniteRangeLaw d M R μ c →
      ∃ a b : ℕ → ℝ, (∀ n, a n ∈ Set.Icc M⁻¹ M ∧ b n ∈ Set.Icc M⁻¹ M ∧
          (∀ i j, ∫ ω, triadicA c hc n ω i j ∂μ = a n * (1 : Matrix (Fin d) (Fin d) ℝ) i j) ∧
          (∀ i j, ∫ ω, triadicB c hc n ω i j ∂μ = b n * (1 : Matrix (Fin d) (Fin d) ℝ) i j) ∧
          0 ≤ a n - (b n)⁻¹ ∧ a n - (b n)⁻¹ ≤ M) ∧ Antitone a ∧ Antitone b ∧
        ∀ n : ℕ, ⌈Real.logb 3 (C₁ * (R + 1))⌉₊ ≤ n →
          a n - (b n)⁻¹ ≤
            C₂ * (3 : ℝ) ^ (-(κ * ((n : ℝ) - ⌈Real.logb 3 (C₁ * (R + 1))⌉₊))) :=
-- FROZEN-STATEMENT-END
  by
    exact LatticeHC.finite_range_rate_frozen_provider hd
