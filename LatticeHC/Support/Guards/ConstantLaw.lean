import LatticeHC.Model.Hypotheses

/-!
# Non-vacuity witnesses for the frozen hypotheses

Constant unit conductances on any probability space satisfy the hypotheses of `p:finite-range` for
every `M ≥ 2` and `R`: their law is a Dirac mass invariant under every lattice symmetry, constant
random variables are independent, and their moments are `2`.
-/

open MeasureTheory ProbabilityTheory LatticeProb

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- The law of the constant unit conductance field on a probability space is the Dirac mass at the
constant field `1`. -/
lemma map_const_one_eq_dirac {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] :
    μ.map (fun _ : Ω => fun _ : Edge d => (1 : ℝ)) = Measure.dirac (fun _ : Edge d => (1 : ℝ)) := by
  rw [Measure.map_const, measure_univ, one_smul]

/-- The Dirac mass at the constant unit field on edges is invariant under every measurable
reindexing of edges. -/
lemma map_dirac_const_one_reindex (f : Edge d → Edge d) :
    (Measure.dirac (fun _ : Edge d => (1 : ℝ))).map (fun (c : Edge d → ℝ) e => c (f e)) =
      Measure.dirac (fun _ : Edge d => (1 : ℝ)) := by
  have hm : Measurable (fun (c : Edge d → ℝ) e => c (f e)) :=
    measurable_pi_lambda _ fun e => measurable_pi_apply (f e)
  rw [Measure.map_dirac' hm]

/-- Independence of constant random variables on a probability space. -/
lemma iIndepFun_const_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {ι : Type*} (β : ι → Type*) [∀ i, MeasurableSpace (β i)]
    (v : ∀ i, β i) :
    iIndepFun (fun (i : ι) (_ : Ω) => v i) μ := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  by_cases h : ∀ i ∈ S, v i ∈ sets i
  · have hpre : ∀ i ∈ S, (fun _ : Ω => v i) ⁻¹' sets i = Set.univ := fun i hi =>
      Set.eq_univ_of_forall fun _ => h i hi
    rw [Finset.prod_congr rfl fun i hi => by rw [hpre i hi, measure_univ]]
    rw [Set.iInter₂_congr hpre]
    simp
  · push Not at h
    obtain ⟨i, hi, hv⟩ := h
    have hempty : (fun _ : Ω => v i) ⁻¹' sets i = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ hx => hv hx
    have hsub : (⋂ j ∈ S, (fun _ : Ω => v j) ⁻¹' sets j) ⊆ ∅ := by
      intro ω hω
      have := Set.mem_iInter₂.1 hω i hi
      rw [hempty] at this
      exact this
    rw [Set.subset_empty_iff.1 hsub, measure_empty]
    exact (Finset.prod_eq_zero hi (by rw [hempty, measure_empty])).symm

/-- **Non-vacuity of the hypotheses of `p:finite-range`**: constant unit conductances, on any
probability space, form a finite-range law for every `M ≥ 2` and `R ≥ 0`. -/
theorem isFiniteRangeLaw_const_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {M : ℝ} (hM : 2 ≤ M) (R : ℝ) :
    IsFiniteRangeLaw d M R μ (fun _ _ => 1) := by
  have hlaw := map_const_one_eq_dirac (d := d) μ
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro x
    rw [hlaw]
    exact map_dirac_const_one_reindex fun e => (x + e.1, e.2)
  · intro σ
    rw [hlaw]
    exact map_dirac_const_one_reindex (permuteEdge σ)
  · intro k
    rw [hlaw]
    exact map_dirac_const_one_reindex (reflectEdge k)
  · intro n E _
    exact iIndepFun_const_one μ (fun k => (E k → ℝ)) fun _ _ => 1
  · intro e
    have hP : (1 : ℝ) ≤ momentExp d := one_le_momentExp d
    have h2 : ENNReal.ofReal 2 ≤ ENNReal.ofReal M := ENNReal.ofReal_le_ofReal hM
    simp only [ENNReal.ofReal_one, ENNReal.one_rpow, lintegral_const, measure_univ, mul_one]
    calc ((1 : ENNReal) + 1) ^ (1 / momentExp d) ≤ ((1 : ENNReal) + 1) ^ (1 : ℝ) :=
          ENNReal.rpow_le_rpow_of_exponent_le (by simp) (by rw [div_le_one (by linarith)]; exact hP)
      _ = ENNReal.ofReal 2 := by
          rw [ENNReal.rpow_one, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one zero_le_one]
          norm_num
      _ ≤ ENNReal.ofReal M := h2

end LatticeHC

end
