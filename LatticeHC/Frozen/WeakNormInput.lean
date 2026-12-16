import LatticeHC.Model
import LatticeHC.Support.WeakNormProvider

/-!
# The lattice weak-norm input (Step 3 of the proof of `p:finite-range`), frozen

The paper's displays `e:weak-input-hc` and `e:weak-input`: "We state the weak-norm input, the lattice version of [AK25, (3.55) and
(3.68) in the proofs of Lemmas 3.7 and 3.8, and (4.17) in Lemma 4.5]. There exist `κ₀(d) ∈ (0,1]`
and `ε₀(d) ∈ (0,1]` such that, for `n ≥ r_R + 4`,
`δ_n² ≤ C(d,M) (Σ_{k=r_R}^n 3^{-κ₀(n−k)} (v_k + δ_k − δ_n) + 3^{-κ₀(n−r_R)})` (e:weak-input-hc),
and such that, if `ε ≤ ε₀` in Step 2, the normalized conductances satisfy, for `n ≥ n₁ + 4`,
`δ_n ≤ C_d (Σ_{k=n₁}^n 3^{-κ₀(n−k)} (v_k + δ_k − δ_n) + 3^{-κ₀(n−n₁)})` (e:weak-input)."
Step 2 of the proof fixes `v_k = E‖𝐗_{□_k} − 𝐗̄_k‖²`, `n₀ ≥ r_R` with `δ_{n₀} ≤ ε/M`, the
normalized conductances `c / D₀` with `D₀ = (a_{n₀}/b_{n₀})^{1/2}`, and
`n₁ = n₀ + ⌈C_d log(2 + M)⌉`.

This is a theorem, proved in this library (`LatticeHC/Support/WeakNorm/`), not an assumed
input. It is stated on its own because it is the interface between Steps 4–5 and the weak-norm machinery.

Transcription decisions:
* Constants: `κ₀`, `ε₀`, `C₀` (the `C(d)` of `r_R`), `C₁` (the `C_d` of `n₁`) and `C₂` (the `C_d`
  of (e:weak-input)) before `M`; `C(d,M)` before `R` and the law.
* `v_k` is `coarseDeviation`, valued in `[0, ∞]`; both displays are stated in `ℝ≥0∞`, where
  `ofReal` of the decrease `δ_k − δ_n` is the decrease itself because `δ` is nonincreasing.
* The second display is stated for every `ε ∈ (0, ε₀]`, every `n₀ ≥ r_R` with `δ_{n₀} ≤ ε/M`, and
  the conductances divided by `(a_{n₀}/b_{n₀})^{1/2}`, with their own means `a'`, `b'`.
-/

-- FROZEN-STATEMENT-BEGIN
open LatticeHC LatticeProb MeasureTheory in
theorem LatticeHC.Frozen.weak_norm_input {d : ℕ} (hd : 2 ≤ d) :
    ∃ κ₀ ε₀ C₀ C₁ C₂ : ℝ, 0 < κ₀ ∧ κ₀ ≤ 1 ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧
      ∀ M : ℝ, 2 ≤ M → ∃ C : ℝ, ∀ R : ℝ, 0 ≤ R →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (c : Ω → Edge d → ℝ) (hc : ∀ ω e, 0 < c ω e), (∀ e, Measurable fun ω => c ω e) →
        IsFiniteRangeLaw d M R μ c → ∀ a b : ℕ → ℝ,
        (∀ n i j, ∫ ω, triadicA c hc n ω i j ∂μ = a n * (1 : Matrix (Fin d) (Fin d) ℝ) i j ∧
          ∫ ω, triadicB c hc n ω i j ∂μ = b n * (1 : Matrix (Fin d) (Fin d) ℝ) i j) →
        (∀ n : ℕ, ⌈Real.logb 3 (C₀ * (R + 1))⌉₊ + 4 ≤ n →
          ENNReal.ofReal ((a n - (b n)⁻¹) ^ 2) ≤ ENNReal.ofReal C *
            (∑ k ∈ Finset.Icc ⌈Real.logb 3 (C₀ * (R + 1))⌉₊ n,
                ENNReal.ofReal ((3 : ℝ) ^ (-(κ₀ * ((n : ℝ) - k)))) *
                  (coarseDeviation μ c hc a b k +
                    ENNReal.ofReal (a k - (b k)⁻¹ - (a n - (b n)⁻¹))) +
              ENNReal.ofReal
                ((3 : ℝ) ^ (-(κ₀ * ((n : ℝ) - ⌈Real.logb 3 (C₀ * (R + 1))⌉₊)))))) ∧
        ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ n₀ : ℕ, ⌈Real.logb 3 (C₀ * (R + 1))⌉₊ ≤ n₀ →
          a n₀ - (b n₀)⁻¹ ≤ ε / M →
          ∀ (c' : Ω → Edge d → ℝ) (hc' : ∀ ω e, 0 < c' ω e),
            (∀ ω e, c' ω e = c ω e / Real.sqrt (a n₀ / b n₀)) → ∀ a' b' : ℕ → ℝ,
            (∀ n i j,
              ∫ ω, triadicA c' hc' n ω i j ∂μ = a' n * (1 : Matrix (Fin d) (Fin d) ℝ) i j ∧
              ∫ ω, triadicB c' hc' n ω i j ∂μ = b' n * (1 : Matrix (Fin d) (Fin d) ℝ) i j) →
            ∀ n : ℕ, n₀ + ⌈C₁ * Real.log (2 + M)⌉₊ + 4 ≤ n →
              ENNReal.ofReal (a' n - (b' n)⁻¹) ≤ ENNReal.ofReal C₂ *
                (∑ k ∈ Finset.Icc (n₀ + ⌈C₁ * Real.log (2 + M)⌉₊) n,
                    ENNReal.ofReal ((3 : ℝ) ^ (-(κ₀ * ((n : ℝ) - k)))) *
                      (coarseDeviation μ c' hc' a' b' k +
                        ENNReal.ofReal (a' k - (b' k)⁻¹ - (a' n - (b' n)⁻¹))) +
                  ENNReal.ofReal ((3 : ℝ) ^ (-(κ₀ *
                    ((n : ℝ) - (n₀ + ⌈C₁ * Real.log (2 + M)⌉₊ : ℕ)))))) :=
-- FROZEN-STATEMENT-END
  by
    exact LatticeHC.weak_norm_input_provider hd
