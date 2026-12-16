import LatticeHC.Support.WeakNorm.WeakInputHC
import LatticeHC.Support.WeakNorm.WeakInputNormalized

/-!
# The weak-norm input, assembled

`LatticeHC.weak_norm_input_provider` has exactly the statement of the frozen anchor
`LatticeHC.Frozen.weak_norm_input`: its first clause is `weak_input_hc` with
`κ₀ = 1/4` and `C₀ = 1`, its second is `weak_input_normalized`.
-/

noncomputable section

open LatticeHC LatticeProb MeasureTheory in
/-- **The weak-norm input** (provider of `LatticeHC.Frozen.weak_norm_input`): (e:weak-input-hc) by
`weak_input_hc` and (e:weak-input) by `weak_input_normalized`, with `κ₀ = 1/4` and `C₀ = 1`. -/
theorem LatticeHC.weak_norm_input_provider {d : ℕ} (hd : 2 ≤ d) :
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
                    ((n : ℝ) - (n₀ + ⌈C₁ * Real.log (2 + M)⌉₊ : ℕ)))))) := by
  obtain ⟨ε₀, C₁, C₂, hε₀, hε₀1, h2⟩ := LatticeHC.weak_input_normalized hd
  refine ⟨1 / 4, ε₀, 1, C₁, C₂, by norm_num, by norm_num, hε₀, hε₀1, fun M hM => ?_⟩
  obtain ⟨C, hC⟩ := LatticeHC.weak_input_hc hd (1 / 4) 1 (by norm_num) le_rfl M hM
  refine ⟨C, ?_⟩
  intro R hR Ω _ μ _ c hc hcm hlaw a b hab
  exact ⟨hC R hR μ c hc hcm hlaw a b hab, h2 1 le_rfl M hM R hR μ c hc hcm hlaw a b hab⟩

end
