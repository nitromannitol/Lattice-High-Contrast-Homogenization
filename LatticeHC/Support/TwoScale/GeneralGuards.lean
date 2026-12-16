import LatticeHC.Support.TwoScale.DirichletProblem
import LatticeHC.Support.TwoScale.GreenMeasurable
import LatticeHC.Support.TwoScale.OpenBox

/-!
# Measurability guards for the general theorem

Guards for `t:general`: every solution `u_L` of `L² L_c u_L = m F` vanishing off the box, and the
bracket `L^{−(d+2)} (mF)ᵀ g_U (mF)`, are measurable functions of the environment, so the lower
integrals of `t:general` are expectations of measurable quantities.
-/

open LatticeProb MeasureTheory

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- **The solution `u_L` is measurable in the environment** (guard for `t:general`): if the
conductances and weights are measurable and positive, every `u_L(ω)` vanishing outside the box and
solving `L² L_c u_L = m F` in it is a measurable function of `ω` at every site, since it equals
`L^{−2} Σ_z g_U(x, z) m_z F_z` (`eq_inv_mul_dirichletGreen_of_mul_condLaplacian`) and the Green
function is measurable. Hence the lower integrals of `t:general` are the expectations of measurable
quantities. -/
theorem measurable_dirichlet_solution (hd : 1 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    (c : Ω → Edge d → ℝ) (hc : ∀ ω e, 0 < c ω e) (hcm : ∀ e, Measurable fun ω => c ω e)
    (m : Ω → Site d → ℝ) (hmm : ∀ x, Measurable fun ω => m ω x) (L : ℕ) (F : Site d → ℝ)
    (uL : Ω → Site d → ℝ) (huL0 : ∀ ω x, x ∉ openBox d L → uL ω x = 0)
    (huL : ∀ ω, ∀ x ∈ openBox d L, (L : ℝ) ^ 2 * condLaplacian (c ω) (uL ω) x = m ω x * F x)
    (x : Site d) :
    Measurable fun ω => uL ω x := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · have h0 : (fun ω => uL ω x) = fun _ => 0 := by
      funext ω
      exact huL0 ω x (by simp [openBox_zero hd])
    rw [h0]
    exact measurable_const
  · have hL2 : ((L : ℝ) ^ 2) ≠ 0 := by positivity
    have hrep : (fun ω => uL ω x) =
        fun ω => ((L : ℝ) ^ 2)⁻¹ * ∑ z ∈ openBox d L,
          dirichletGreen (c ω) (openBox d L) x z * (m ω z * F z) := funext fun ω =>
      eq_inv_mul_dirichletGreen_of_mul_condLaplacian hd (c ω) (hc ω) (openBox d L) (uL ω)
        (fun z => m ω z * F z) hL2 (huL0 ω) (huL ω) x
    rw [hrep]
    refine Measurable.const_mul (Finset.measurable_sum _ fun z _ => ?_) _
    exact (measurable_dirichletGreen c hcm _ x z).mul ((hmm z).mul measurable_const)

/-- **The bracket of `t:general` is measurable in the environment** (guard): for measurable
conductances and weights, `ω ↦ L^{−(d+2)} Σ_{x,z} m_x F_x g_U(x, z) m_z F_z` is measurable, so the
lower integral in `(e:general-bracket)` is the expectation of a measurable quantity. -/
theorem measurable_bracket {Ω : Type*} [MeasurableSpace Ω] (c : Ω → Edge d → ℝ)
    (hcm : ∀ e, Measurable fun ω => c ω e) (m : Ω → Site d → ℝ)
    (hmm : ∀ x, Measurable fun ω => m ω x) (L : ℕ) (F : Site d → ℝ) :
    Measurable fun ω => (L : ℝ) ^ (-((d : ℝ) + 2)) * ∑ x ∈ openBox d L, ∑ z ∈ openBox d L,
      m ω x * F x * dirichletGreen (c ω) (openBox d L) x z * (m ω z * F z) := by
  refine Measurable.const_mul ?_ _
  refine Finset.measurable_sum _ fun x _ => ?_
  refine Finset.measurable_sum _ fun z _ => ?_
  exact ((((hmm x).mul measurable_const).mul (measurable_dirichletGreen c hcm _ x z))).mul
    ((hmm z).mul measurable_const)

end LatticeHC

end
