import LatticeHC.Model

/-!
# Transfer of the standing hypotheses along almost sure modifications

The standing hypotheses of Theorem `t:general` (stationarity, (H1), (H2), (H3)) depend on the
fields only through their laws: they are statements about pushforwards `μ.map c`, `μ.map (c_R)`,
about integrals and `L^p` norms of expressions in the pointwise values of `c` and `c_R`, and about
independence of restrictions of `c_R`. Hence they transfer to an almost sure modification of the
conductances `c` and of the approximations `c_R`.

These lemmas let a field that is positive only almost surely (such as the i.i.d. two-point witness
`bernoulliEdgeLaw`) be modified on a null set into a pointwise positive field satisfying the same
hypotheses, which is what the frozen anchors ask. Stationarity transfers because the lattice action
is measure preserving, so an almost sure identity pulls back along each `τ_x`. (H3) involves the
conductances `c` only, so it needs no modification of the approximations.
-/

namespace LatticeHC

open MeasureTheory ProbabilityTheory LatticeProb

open scoped ENNReal

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- (H1) transfers along almost sure modifications of `c` and of every `c_R`. -/
theorem hypH1_of_ae_eq {M : ℝ} {c c' : Ω → Edge d → ℝ} {m : Ω → Site d → ℝ}
    {cR cR' : ℕ → Ω → Edge d → ℝ}
    (hc : ∀ᵐ ω ∂μ, c' ω = c ω) (hcR : ∀ R, ∀ᵐ ω ∂μ, cR' R ω = cR R ω)
    (h : HypH1 d M μ c m cR) : HypH1 d M μ c' m cR' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hmc : μ.map c' = μ.map c := Measure.map_congr hc
  have hmR : ∀ R, μ.map (cR' R) = μ.map (cR R) := fun R => Measure.map_congr (hcR R)
  refine ⟨fun R hR => (hmR R) ▸ h1 R hR, hmc ▸ h2, fun R hR => (hmR R) ▸ h3 R hR,
    fun e x R hR => ?_⟩
  refine le_of_eq_of_le (lintegral_congr_ae ?_) (h4 e x R hR)
  filter_upwards [hc, hcR R] with ω hω1 hω2
  simp only [hω1, hω2]

/-- (H2) transfers along almost sure modifications of `c` and of every `c_R`. -/
theorem hypH2_of_ae_eq {γ M : ℝ} {c c' : Ω → Edge d → ℝ} {cR cR' : ℕ → Ω → Edge d → ℝ}
    (hc : ∀ᵐ ω ∂μ, c' ω = c ω) (hcR : ∀ R, ∀ᵐ ω ∂μ, cR' R ω = cR R ω)
    (h : HypH2 d γ M μ c cR) : HypH2 d γ M μ c' cR' := by
  intro R hR
  obtain ⟨hfr, hnorm⟩ := h R hR
  refine ⟨?_, fun e => ?_⟩
  · intro n E hE
    refine (iIndepFun_congr fun k => ?_).2 (hfr n E hE)
    exact (hcR R).mono fun ω hω => funext fun e => by simp only [hω]
  · refine le_of_eq_of_le ?_ (hnorm e)
    have e1 : (fun ω => c' ω e / cR' R ω e - 1) =ᵐ[μ] fun ω => c ω e / cR R ω e - 1 := by
      filter_upwards [hc, hcR R] with ω hω1 hω2
      simp only [hω1, hω2]
    have e2 : (fun ω => cR' R ω e / c' ω e - 1) =ᵐ[μ] fun ω => cR R ω e / c ω e - 1 := by
      filter_upwards [hc, hcR R] with ω hω1 hω2
      simp only [hω1, hω2]
    rw [eLpNorm_congr_ae e1, eLpNorm_congr_ae e2]

/-- (H3) transfers along an almost sure modification of `c`. -/
theorem hypH3_of_ae_eq {M : ℝ} {c c' : Ω → Edge d → ℝ} {m : Ω → Site d → ℝ}
    (hc : ∀ᵐ ω ∂μ, c' ω = c ω) (h : HypH3 d M μ c m) : HypH3 d M μ c' m := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, fun U a ha => ⟨?_, (h2 U a ha).2⟩⟩
  refine le_of_eq_of_le (eLpNorm_congr_ae ?_) (h2 U a ha).1
  filter_upwards [hc] with ω hω
  simp only [hω]

/-- Stationarity transfers along an almost sure modification of `c`, because the action is
measure preserving. -/
theorem isStationary_of_ae_eq (τ : LatticeAction d μ) {c c' : Ω → Edge d → ℝ}
    (hc : ∀ᵐ ω ∂μ, c' ω = c ω) (h : IsStationary τ c) : IsStationary τ c' := by
  intro x e
  have hpull : ∀ᵐ ω ∂μ, c' (τ.act x ω) = c (τ.act x ω) :=
    ae_of_ae_map (τ.measurable_act x).aemeasurable (by rw [τ.map_act x]; exact hc)
  filter_upwards [hc, hpull, h x e] with ω h1 h2 h3
  rw [h1, h2]
  exact h3

end LatticeHC
