import LatticeHC.Support.Guards.ThomsonLowerBound
import LatticeHC.Support.Guards.FlowAll
import LatticeHC.Support.Guards.GreenGradAnySet

/-!
# The Dirichlet form of a field bounded below

For a deterministic conductance field `c` bounded below by `lam > 0`, the Dirichlet form
`Σ_{x ∈ U} a_x (g_U a)_x` is at most a constant times the kernel form `𝒦(a)`, with no
probabilistic input. The route is Thomson's principle (`sum_mul_dirichletGreen_le_inv_mul`): the
Dirichlet form is at most `lam⁻¹` times the unweighted energy of the Green flow `flowOf U a`, and
the unweighted energy of that flow is bounded by `𝒦(a)` through the Green-kernel gradient estimate
(`exists_sum_greenGrad_mul_le`) applied to the finitely many edges of a set `S` containing `U` and
its incoming translates.

This is the deterministic core of the first clause of (H3) for the non-degenerate witness, whose
conductances lie in `{2, 1/2}` and are therefore bounded below by `1/2`. No measurability or
probability enters this file; the expectation is added in the guard assembly.
-/

namespace LatticeHC

open LatticeProb

variable {d : ℕ}

noncomputable section

/-- The Green-kernel gradient along an edge, scaled by `(2d)^{-1}`. -/
private def greenStep (y : Site d) (e : Edge d) : ℝ :=
  (srwGreenInf d (e.tgt - y) - srwGreenInf d (e.src - y)) / (2 * (d : ℝ))

/-- The Green flow is the sum of the scaled Green-kernel gradients. -/
private theorem flowOf_eq_sum_greenStep (U : Finset (Site d)) (a : Site d → ℝ) (e : Edge d) :
    flowOf U a e = ∑ y ∈ U, a y * greenStep y e :=
  rfl

/-- The absolute value of the scaled Green-kernel gradient. -/
private theorem abs_greenStep (hd : 3 ≤ d) (y : Site d) (e : Edge d) :
    |greenStep y e| =
      |srwGreenInf d (e.tgt - y) - srwGreenInf d (e.src - y)| / (2 * (d : ℝ)) := by
  have h2 : 0 < 2 * (d : ℝ) := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  rw [greenStep, abs_div, abs_of_pos h2]

/-- **The unweighted energy of the Green flow is bounded by the kernel form.** -/
theorem exists_sum_flowOf_sq_le_kernelForm (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U S : Finset (Site d)) (a : Site d → ℝ),
      ∑ x ∈ S, ∑ j : Fin d, flowOf U a (x, j) ^ 2 ≤ C * kernelForm U a := by
  obtain ⟨Cg, hCg, hgrad⟩ := exists_sum_greenGrad_mul_le (d := d) hd
  have h2 : 0 < 2 * (d : ℝ) := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have h2sq : (2 * (d : ℝ)) ^ 2 = 4 * (d : ℝ) ^ 2 := by ring
  have hc2 : (2 * (d : ℝ)) ≠ 0 := h2.ne'
  refine ⟨Cg / (4 * (d : ℝ) ^ 2), by positivity, fun U S a => ?_⟩
  let T : Finset (Edge d) := S.product (Finset.univ : Finset (Fin d))
  have hT : ∀ y z : Site d,
      ∑ e ∈ T, |greenStep y e| * |greenStep z e| ≤
        (Cg / (4 * (d : ℝ) ^ 2)) * (1 + euclidNorm (y - z)) ^ (2 - (d : ℝ)) := by
    intro y z
    have h1 : ∑ e ∈ T, |greenStep y e| * |greenStep z e| =
        (1 / (2 * (d : ℝ)) ^ 2) * ∑ e ∈ T,
          |srwGreenInf d (e.tgt - y) - srwGreenInf d (e.src - y)| *
            |srwGreenInf d (e.tgt - z) - srwGreenInf d (e.src - z)| := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [abs_greenStep hd, abs_greenStep hd]
      field_simp [hc2]
    rw [h1]
    have hg := hgrad T y z
    calc (1 / (2 * (d : ℝ)) ^ 2) *
          (∑ e ∈ T,
            |srwGreenInf d (e.tgt - y) - srwGreenInf d (e.src - y)| *
              |srwGreenInf d (e.tgt - z) - srwGreenInf d (e.src - z)|)
        ≤ (1 / (2 * (d : ℝ)) ^ 2) * (Cg * (1 + euclidNorm (y - z)) ^ (2 - (d : ℝ))) := by
          gcongr
      _ = (Cg / (4 * (d : ℝ) ^ 2)) * (1 + euclidNorm (y - z)) ^ (2 - (d : ℝ)) := by
          rw [h2sq]
          ring
  have hexpand : (∑ e ∈ T, (∑ y ∈ U, |a y| * |greenStep y e|) ^ 2) =
      ∑ y ∈ U, ∑ z ∈ U, |a y| * |a z| *
        ∑ e ∈ T, |greenStep y e| * |greenStep z e| := by
    simp only [sq, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by ring
  calc ∑ x ∈ S, ∑ j : Fin d, flowOf U a (x, j) ^ 2
      ≤ ∑ x ∈ S, ∑ j : Fin d, (∑ y ∈ U, |a y| * |greenStep y (x, j)|) ^ 2 := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun j _ => ?_
        rw [flowOf_eq_sum_greenStep]
        calc (∑ y ∈ U, a y * greenStep y (x, j)) ^ 2
            = |∑ y ∈ U, a y * greenStep y (x, j)| ^ 2 := (sq_abs _).symm
          _ ≤ (∑ y ∈ U, |a y * greenStep y (x, j)|) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _)
                (Finset.abs_sum_le_sum_abs _ _) 2
          _ = (∑ y ∈ U, |a y| * |greenStep y (x, j)|) ^ 2 := by
              congr 1
              exact Finset.sum_congr rfl fun y _ => abs_mul _ _
    _ = ∑ e ∈ T, (∑ y ∈ U, |a y| * |greenStep y e|) ^ 2 := by
        exact (Finset.sum_product S (Finset.univ : Finset (Fin d))
          (fun e => (∑ y ∈ U, |a y| * |greenStep y e|) ^ 2)).symm
    _ = ∑ y ∈ U, ∑ z ∈ U, |a y| * |a z| *
          ∑ e ∈ T, |greenStep y e| * |greenStep z e| := hexpand
    _ ≤ ∑ y ∈ U, ∑ z ∈ U, |a y| * |a z| *
          ((Cg / (4 * (d : ℝ) ^ 2)) * (1 + euclidNorm (y - z)) ^ (2 - (d : ℝ))) := by
        refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ => ?_
        gcongr
        exact hT y z
    _ = (Cg / (4 * (d : ℝ) ^ 2)) * kernelForm U a := by
        rw [kernelForm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [abs_mul]
        ring

/-- The Dirichlet form of a source is nonnegative for positive conductances. -/
theorem dirichletForm_nonneg (hd : 1 ≤ d) (c : Edge d → ℝ) (hc : ∀ e, 0 < c e)
    (U : Finset (Site d)) (a : Site d → ℝ) :
    0 ≤ ∑ x ∈ U, a x * (∑ z ∈ U, dirichletGreen c U x z * a z) := by
  let S : Finset (Site d) :=
    U ∪ U.biUnion (fun y => Finset.univ.image (fun j : Fin d => y - unit j))
  have hS : ∀ x (j : Fin d), (x ∈ U ∨ x + unit j ∈ U) → x ∈ S := by
    intro x j hx
    rcases hx with hx | hx
    · exact Finset.mem_union_left _ hx
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨x + unit j, hx, ?_⟩)
      exact Finset.mem_image.2 ⟨j, Finset.mem_univ j, by simp⟩
  rw [sum_mul_dirichletGreen_eq_energy_of_solution hd c hc U S a hS]
  exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (hc (x, j)).le (sq_nonneg _)

/-- **The Dirichlet form of a field bounded below is bounded by the kernel form**: there is `C`
such that for every conductance field `c ≥ lam > 0` and every source `a` supported in `U`,
`Σ_{x ∈ U} a_x (g_U a)_x ≤ lam⁻¹ C 𝒦(a)`. -/
theorem exists_dirichletForm_le_kernelForm (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : Edge d → ℝ) (_hc : ∀ e, 0 < c e)
      (lam : ℝ) (_hlam : 0 < lam) (_hcl : ∀ e, lam ≤ c e)
      (U : Finset (Site d)) (a : Site d → ℝ) (_ha : ∀ x, x ∉ U → a x = 0),
      ∑ x ∈ U, a x * (∑ z ∈ U, dirichletGreen c U x z * a z) ≤
        lam⁻¹ * (C * kernelForm U a) := by
  obtain ⟨C, hC, hflow⟩ := exists_sum_flowOf_sq_le_kernelForm (d := d) hd
  refine ⟨C, hC, fun c hc lam hlam hcl U a ha => ?_⟩
  let S : Finset (Site d) :=
    U ∪ U.biUnion (fun y => Finset.univ.image (fun j : Fin d => y - unit j))
  have hS : ∀ x (j : Fin d), (x ∈ U ∨ x + unit j ∈ U) → x ∈ S := by
    intro x j hx
    rcases hx with hx | hx
    · exact Finset.mem_union_left _ hx
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨x + unit j, hx, ?_⟩)
      exact Finset.mem_image.2 ⟨j, Finset.mem_univ j, by simp⟩
  have hJ : ∀ x ∈ U,
      ∑ j : Fin d, (flowOf U a (x - unit j, j) - flowOf U a (x, j)) = a x :=
    fun x _ => sum_flowOf_divergence hd U a ha x
  have h1 := sum_mul_dirichletGreen_le_inv_mul (d := d) (by omega) c hc hlam hcl U S a
    (flowOf U a) hJ hS
  have h2 : ∑ x ∈ S, ∑ j : Fin d, flowOf U a (x, j) ^ 2 ≤ C * kernelForm U a := hflow U S a
  calc ∑ x ∈ U, a x * (∑ z ∈ U, dirichletGreen c U x z * a z)
      ≤ lam⁻¹ * ∑ x ∈ S, ∑ j : Fin d, flowOf U a (x, j) ^ 2 := h1
    _ ≤ lam⁻¹ * (C * kernelForm U a) := by gcongr

end

end LatticeHC
