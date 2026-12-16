import LatticeHC.Support.AppendixA.CoarseMomentBounds

/-!
# The moments of the weights under (H1)

For `d ≥ 1`, (H1) gives `E m_x^q ≤ M^q` for every
`0 ≤ q ≤ momentExp d`.
-/

open LatticeProb MeasureTheory

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- **The moments of the weights under (H1)**: for
`d ≥ 1` (so that edges exist), (H1) bounds `E m_x^P ≤ M^P` with `P = momentExp d`, hence, on a
probability space, `E m_x^q ≤ M^q` for every `0 ≤ q ≤ P` (Lyapunov's inequality). -/
theorem lintegral_weight_rpow_le_of_hypH1 (hd : 1 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M : ℝ} {c : Ω → Edge d → ℝ} {m : Ω → Site d → ℝ}
    {cR : ℕ → Ω → Edge d → ℝ} (hmm : ∀ x, Measurable fun ω => m ω x)
    (hH1 : HypH1 d M μ c m cR) {q : ℝ} (hq : 0 ≤ q) (hqP : q ≤ momentExp d) (x : Site d) :
    ∫⁻ ω, ENNReal.ofReal (m ω x) ^ q ∂μ ≤ ENNReal.ofReal M ^ q := by
  have hP : 0 < momentExp d := momentExp_pos d
  have hmom := hH1.2.2.2 (0, ⟨0, hd⟩) x 2 le_rfl
  have hm : Measurable fun ω => ENNReal.ofReal (m ω x) :=
    ENNReal.measurable_ofReal.comp (hmm x)
  refine lintegral_rpow_le_of_le_exponent hm.aemeasurable hP hq hqP ?_
  exact le_trans (lintegral_mono fun ω => le_add_self) hmom

end LatticeHC

end
