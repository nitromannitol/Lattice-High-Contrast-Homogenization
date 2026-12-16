import LatticeHC.Model

/-!
# Measurability of the Dirichlet Green function

Every entry of `g_U = L_{c,U}⁻¹` is a measurable function of the environment when the
conductances are.
-/

open LatticeProb

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- The determinant of a matrix is a measurable function of its entries. -/
theorem measurable_matrix_det_entries {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Measurable fun f : ι → ι → ℝ => (Matrix.of f).det := by
  have : Continuous fun f : ι → ι → ℝ => (Matrix.of f).det :=
    Continuous.matrix_det (continuous_id.matrixOf)
  exact this.measurable

/-- Each entry of the adjugate of a matrix is a measurable function of its entries. -/
theorem measurable_matrix_adjugate_entry {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    Measurable fun f : ι → ι → ℝ => (Matrix.of f).adjugate i j := by
  have : Continuous fun f : ι → ι → ℝ => (Matrix.of f).adjugate i j := by
    have h : Continuous fun f : ι → ι → ℝ => (Matrix.of f).adjugate :=
      Continuous.matrix_adjugate (continuous_id.matrixOf)
    exact h.matrix_elem i j
  exact this.measurable

/-- Each entry of the inverse of a real matrix is a measurable function of its entries
(`A⁻¹ = Ring.inverse (det A) • adjugate A`). -/
theorem measurable_matrix_inv_entry {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    Measurable fun f : ι → ι → ℝ => (Matrix.of f)⁻¹ i j := by
  have h : (fun f : ι → ι → ℝ => (Matrix.of f)⁻¹ i j) =
      fun f => (Matrix.of f).det⁻¹ * (Matrix.of f).adjugate i j := by
    funext f
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rfl
  rw [h]
  exact (measurable_matrix_det_entries.inv).mul (measurable_matrix_adjugate_entry i j)

/-- Each entry of the conductance Laplacian restricted to `U × U` is measurable in the
environment when every conductance is. -/
theorem measurable_condLaplacianU_entry {Ω : Type*} [MeasurableSpace Ω] (c : Ω → Edge d → ℝ)
    (hcm : ∀ e, Measurable fun ω => c ω e) (U : Finset (Site d)) (x z : U) :
    Measurable fun ω => condLaplacianU (c ω) U x z := by
  unfold condLaplacianU condLaplacian
  refine Finset.measurable_sum _ fun j _ => ?_
  exact (((hcm _).mul measurable_const).add ((hcm _).mul measurable_const))

/-- **The Dirichlet Green function is measurable in the environment**: if every conductance is
measurable, so is every entry of `g_U = L_{c,U}⁻¹` (the entries of `L_{c,U}` are linear in `c`,
and `A⁻¹ = Ring.inverse (det A) • adjugate A` is a measurable function of the entries). -/
theorem measurable_dirichletGreen {Ω : Type*} [MeasurableSpace Ω] (c : Ω → Edge d → ℝ)
    (hcm : ∀ e, Measurable fun ω => c ω e) (U : Finset (Site d)) (x z : Site d) :
    Measurable fun ω => dirichletGreen (c ω) U x z := by
  unfold dirichletGreen
  by_cases hx : x ∈ U
  · by_cases hz : z ∈ U
    · simp only [hx, hz, dite_true]
      have hmat : Measurable fun ω => fun i j : U => condLaplacianU (c ω) U i j :=
        measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j =>
          measurable_condLaplacianU_entry c hcm U i j
      exact (measurable_matrix_inv_entry (⟨x, hx⟩ : U) ⟨z, hz⟩).comp hmat
    · simp [hz]
  · simp [hx]

end LatticeHC

end
