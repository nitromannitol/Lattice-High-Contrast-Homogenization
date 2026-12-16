import LatticeHC.Support.AppendixA.OptimizerPair
import LatticeHC.Support.TwoScale.DirichletProblem
import LatticeHC.Support.TwoScale.GreenMeasurable

/-!
# Measurability of the Dirichlet optimizers

On its cube, the Dirichlet optimizer of an optimizer pair is unique, equal to
`p·x − Σ_y g_U(x, y) L_c(p·x)(y)`, hence a measurable function of the environment.
-/

open LatticeProb

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- A vertex of the cube off its vertex boundary exists only if `L ≥ 1` (in dimension `d ≥ 1`). -/
theorem one_le_of_mem_latticeCube_of_not_mem_vertexBoundary (hd : 1 ≤ d) {z x : Site d} {L : ℕ}
    (hx : x ∈ latticeCube z L) (hxb : x ∉ vertexBoundary z L) : 1 ≤ L := by
  have h := ((mem_latticeCube_iff_coord z _ L).1
    (unit_neighbours_mem_latticeCube hx hxb ⟨0, hd⟩).1 ⟨0, hd⟩).2
  have h2 := ((mem_latticeCube_iff_coord z _ L).1 hx ⟨0, hd⟩).1
  simp only [Pi.add_apply, unit, Pi.single_eq_same] at h
  omega

/-- **The Dirichlet optimizer is measurable in the environment**: if, for every `ω`,
`(u_N(ω), u_D(ω))` is an optimizer pair on the cube `z + {0, …, L}^d` for measurable positive
conductances, then `ω ↦ u_D(ω, x)` is measurable at
every site `x` of the cube. On the cube `u_D` is unique: `h = u_D − p·x` vanishes on the vertex
boundary and `L_c h = −L_c(p·x)` in the interior `U` (`IsOptimizerPair.condLaplacian_eq_zero` with
the critical-point clause), so `u_D(x) = p·x − Σ_{y ∈ U} g_U(x, y) L_c(p·x)(y)`, a measurable
function of `ω` (`measurable_dirichletGreen`). -/
theorem measurable_optimizer_of_isOptimizerPair (hd : 1 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    (c : Ω → Edge d → ℝ) (hc : ∀ ω e, 0 < c ω e) (hcm : ∀ e, Measurable fun ω => c ω e)
    (z : Site d) (L : ℕ) (p q : Fin d → ℝ) (uN uD : Ω → Site d → ℝ)
    (hpair : ∀ ω, IsOptimizerPair (c ω) z L (fun e _ => hc ω e) p q (uN ω) (uD ω))
    (x : Site d) (hx : x ∈ latticeCube z L) :
    Measurable fun ω => uD ω x := by
  classical
  by_cases hxb : x ∈ vertexBoundary z L
  · have hconst : (fun ω => uD ω x) = fun _ => affine p x :=
      funext fun ω => (hpair ω).2.2.1 x hxb
    rw [hconst]
    exact measurable_const
  · have hL := one_le_of_mem_latticeCube_of_not_mem_vertexBoundary hd hx hxb
    set U : Finset (Site d) := (latticeCube z L).filter (fun y => y ∉ vertexBoundary z L) with hU
    set h : Ω → Site d → ℝ := fun ω y => if y ∈ U then uD ω y - affine p y else 0 with hh_def
    have hmemU : ∀ y, y ∈ U ↔ y ∈ latticeCube z L ∧ y ∉ vertexBoundary z L := fun y => by
      rw [hU, Finset.mem_filter]
    have hh : ∀ ω y, y ∈ latticeCube z L → h ω y = uD ω y - affine p y := by
      intro ω y hy
      by_cases hyb : y ∈ vertexBoundary z L
      · have hyU : y ∉ U := fun hyU => ((hmemU y).1 hyU).2 hyb
        rw [hh_def]
        simp only [hyU, if_false]
        rw [(hpair ω).2.2.1 y hyb, sub_self]
      · have hyU : y ∈ U := (hmemU y).2 ⟨hy, hyb⟩
        rw [hh_def]
        simp only [hyU, if_true]
    have hlap : ∀ ω, ∀ y ∈ U,
        condLaplacian (c ω) (h ω) y = -condLaplacian (c ω) (affine p) y := by
      intro ω y hy
      obtain ⟨hy1, hy2⟩ := (hmemU y).1 hy
      have h1 : condLaplacian (c ω) (h ω) y =
          condLaplacian (c ω) (fun w => uD ω w - affine p w) y := by
        unfold condLaplacian
        refine Finset.sum_congr rfl fun j _ => ?_
        obtain ⟨hp, hm⟩ := unit_neighbours_mem_latticeCube hy1 hy2 j
        rw [hh ω y hy1, hh ω _ hp, hh ω _ hm]
      rw [h1, condLaplacian_sub, (hpair ω).condLaplacian_dirichlet_eq_zero hL hy1 hy2, zero_sub]
    have hsol : ∀ ω y, h ω y =
        ∑ w ∈ U, dirichletGreen (c ω) U y w * (-condLaplacian (c ω) (affine p) w) :=
      fun ω => eq_dirichletGreen_of_condLaplacian hd (c ω) (hc ω) U (h ω) _
        (fun y hy => by rw [hh_def]; simp only [hy, if_false]) (hlap ω)
    have hrepr : (fun ω => uD ω x) = fun ω => affine p x +
        ∑ w ∈ U, dirichletGreen (c ω) U x w * (-condLaplacian (c ω) (affine p) w) := by
      funext ω
      have h1 := hh ω x hx
      rw [hsol ω x] at h1
      linarith
    rw [hrepr]
    refine measurable_const.add (Finset.measurable_sum _ fun w _ => ?_)
    refine (measurable_dirichletGreen c hcm U x w).mul (Measurable.neg ?_)
    unfold condLaplacian
    refine Finset.measurable_sum _ fun j _ => ?_
    exact ((hcm _).mul measurable_const).add ((hcm _).mul measurable_const)

end LatticeHC

end
