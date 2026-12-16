import LatticeHC.Support.AppendixA.CoarseDefs

/-!
# Finite range of dependence under modification and for the approximations

The hypotheses of `p:finite-range` pass to an almost sure modification of the conductances, and
the local approximations `c_R` of (H1)-(H2) satisfy them with range `M R` (the transfer of
`p:coarse`).
-/

universe u

open MeasureTheory ProbabilityTheory Filter Topology LatticeProb Matrix
open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- **Transfer of `IsFiniteRangeLaw` along an almost sure modification.** (The laws agree
by `Measure.map_congr`; `iIndepFun_congr` for the independence; `lintegral_congr_ae` for the
moments.) -/
theorem isFiniteRangeLaw_of_ae_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {M R : ℝ}
    {c c' : Ω → Edge d → ℝ} (hae : ∀ᵐ ω ∂μ, c' ω = c ω)
    (h : IsFiniteRangeLaw d M R μ c) : IsFiniteRangeLaw d M R μ c' := by
  obtain ⟨hst, hsym, hfr, hmom⟩ := h
  have hmap : μ.map c' = μ.map c := Measure.map_congr hae
  refine ⟨hmap ▸ hst, hmap ▸ hsym, ?_, fun e => ?_⟩
  · intro n E hE
    refine (iIndepFun_congr (fun k => ?_)).2 (hfr n E hE)
    exact hae.mono fun ω hω => funext fun e => by simp only [hω]
  · have hint : ∫⁻ ω, ENNReal.ofReal (c' ω e) ^ momentExp d +
        ENNReal.ofReal (c' ω e) ^ (-momentExp d) ∂μ =
        ∫⁻ ω, ENNReal.ofReal (c ω e) ^ momentExp d +
        ENNReal.ofReal (c ω e) ^ (-momentExp d) ∂μ :=
      lintegral_congr_ae (hae.mono fun ω hω => by simp only [hω])
    rw [hint]
    exact hmom e

/-- **`IsFiniteRangeLaw` from (H1), (H2)**: for `R ≥ 2`, `cR R` is a finite-range law with
parameters `(M, M R)`. The moment clause is the `q = P` case of (H1) (each summand is at most
the sum), the other clauses are (H1), (H2). -/
theorem isFiniteRangeLaw_cR {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {γ M : ℝ}
    {c : Ω → Edge d → ℝ} {m : Ω → Site d → ℝ} {cR : ℕ → Ω → Edge d → ℝ}
    (hH1 : HypH1 d M μ c m cR) (hH2 : HypH2 d γ M μ c cR) {R : ℕ} (hR : 2 ≤ R) :
    IsFiniteRangeLaw d M (M * R) μ (cR R) := by
  obtain ⟨hst, -, hsym, hmom⟩ := hH1
  have hP : (0 : ℝ) < momentExp d := momentExp_pos d
  refine ⟨hst R hR, hsym R hR, (hH2 R hR).1, fun e => ?_⟩
  calc (∫⁻ ω, ENNReal.ofReal (cR R ω e) ^ momentExp d +
          ENNReal.ofReal (cR R ω e) ^ (-momentExp d) ∂μ) ^ (1 / momentExp d)
      ≤ (ENNReal.ofReal M ^ momentExp d) ^ (1 / momentExp d) := by
        refine ENNReal.rpow_le_rpow (le_trans ?_ (hmom e 0 R hR)) (by positivity)
        refine lintegral_mono fun ω => ?_
        generalize ENNReal.ofReal (c ω e) ^ momentExp d = a
        generalize ENNReal.ofReal (c ω e) ^ (-momentExp d) = b
        generalize ENNReal.ofReal (m ω 0) ^ momentExp d = f
        generalize ENNReal.ofReal (cR R ω e) ^ momentExp d = g
        generalize ENNReal.ofReal (cR R ω e) ^ (-momentExp d) = h
        calc g + h ≤ a + b + g + h := add_le_add (le_add_self : g ≤ a + b + g) le_rfl
          _ ≤ a + b + g + h + f := le_self_add
    _ = ENNReal.ofReal M := by
        rw [one_div, ENNReal.rpow_rpow_inv hP.ne']

end LatticeHC

end
