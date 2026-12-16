import LatticeHC.Model.CoarseMoments
import LatticeHC.Support.AppendixA.CoarseDefs
import LatticeHC.Support.AppendixA.CoarseRestrictMeasurable

/-!
# Measurability of the coarse-grained matrices

For random positive conductances `c`, the coarse-grained matrices `A_{□_n}` and `B_{□_n}` on the
triadic cube `□_n = {0, …, 3^n}^d` are random variables. Their entries are the case `z = 0`,
`L = 3^n` of the measurability of the entries of `A_□` and `B_□` of a fixed cube as functions of
the conductances on its edges (`measurable_coarseAR`, `measurable_coarseBR`); the random
conductances are composed with the restriction to the edges of `□_n`.
-/

namespace LatticeHC

open MeasureTheory LatticeProb

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- The coarse-grained matrix `A_{□_n}` of measurable positive conductances has measurable
entries. -/
theorem measurable_triadicA {c : Ω → Edge d → ℝ} (hcm : Measurable c) (hc : ∀ ω e, 0 < c ω e)
    (n : ℕ) (i j : Fin d) : Measurable fun ω => triadicA c hc n ω i j := by
  have hres : Measurable fun ω => (fun e : edgesOf (0 : Site d) (3 ^ n) => c ω e.1) :=
    measurable_pi_lambda _ fun e => (measurable_pi_apply e.1).comp hcm
  have heq : (fun ω => triadicA c hc n ω i j) =
      fun ω => coarseAR (0 : Site d) (3 ^ n) (fun e => c ω e.1) i j :=
    funext fun ω => congrFun (congrFun (coarseA_eq_coarseAR (c ω) (hc ω) 0 (3 ^ n)) i) j
  rw [heq]
  exact (measurable_coarseAR (0 : Site d) (3 ^ n) i j).comp hres

/-- The coarse-grained matrix `B_{□_n}` of measurable positive conductances has measurable
entries. -/
theorem measurable_triadicB {c : Ω → Edge d → ℝ} (hcm : Measurable c) (hc : ∀ ω e, 0 < c ω e)
    (n : ℕ) (i j : Fin d) : Measurable fun ω => triadicB c hc n ω i j := by
  have hres : Measurable fun ω => (fun e : edgesOf (0 : Site d) (3 ^ n) => c ω e.1) :=
    measurable_pi_lambda _ fun e => (measurable_pi_apply e.1).comp hcm
  have heq : (fun ω => triadicB c hc n ω i j) =
      fun ω => coarseBR (0 : Site d) (3 ^ n) (fun e => c ω e.1) i j :=
    funext fun ω => congrFun (congrFun (coarseB_eq_coarseBR (c ω) (hc ω) 0 (3 ^ n)) i) j
  rw [heq]
  exact (measurable_coarseBR (0 : Site d) (3 ^ n) i j).comp hres

end LatticeHC
