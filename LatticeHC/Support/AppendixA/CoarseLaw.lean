import LatticeHC.Model
import LatticeHC.Support.AppendixA.CoarseDefs
import LatticeHC.Support.AppendixA.CoarseDuality
import LatticeHC.Support.AppendixA.CoarseEntryIntegrable
import LatticeHC.Support.AppendixA.CoarseFirstRecursion
import LatticeHC.Support.AppendixA.CoarseGeometricDecay
import LatticeHC.Support.AppendixA.CoarseMeasurable
import LatticeHC.Support.AppendixA.CoarseMomentBounds
import LatticeHC.Support.AppendixA.CoarseMomentFacts
import LatticeHC.Support.AppendixA.CoarseMomentsLq
import LatticeHC.Support.AppendixA.CoarsePermute
import LatticeHC.Support.AppendixA.CoarseReflect
import LatticeHC.Support.AppendixA.CoarseRestrictMeasurable
import LatticeHC.Support.AppendixA.CoarseSandwichNorm
import LatticeHC.Support.AppendixA.CoarseScaling
import LatticeHC.Support.AppendixA.CoarseSideRate
import LatticeHC.Support.AppendixA.CoarseTranslate
import LatticeHC.Support.AppendixA.CoefficientUpper
import LatticeHC.Support.AppendixA.CoefficientUpperB
import LatticeHC.Support.AppendixA.CorrectorCurl
import LatticeHC.Support.AppendixA.CorrectorDiv
import LatticeHC.Support.AppendixA.CorrectorField
import LatticeHC.Support.AppendixA.CorrectorMean
import LatticeHC.Support.AppendixA.CubeTiling
import LatticeHC.Support.AppendixA.DiffusivityIdentification
import LatticeHC.Support.AppendixA.DirichletHarmonic
import LatticeHC.Support.AppendixA.ExpectedCubeForms
import LatticeHC.Support.AppendixA.FaceWeight
import LatticeHC.Support.AppendixA.FiniteRangeTransfer
import LatticeHC.Support.AppendixA.HarmonicCoordinate
import LatticeHC.Support.AppendixA.HypMoments
import LatticeHC.Support.AppendixA.MeanProduct
import LatticeHC.Support.AppendixA.PartitionAverageA
import LatticeHC.Support.AppendixA.PartitionAverageB
import LatticeHC.Support.AppendixA.Sandwich
import LatticeHC.Support.AppendixA.UniverseReduction

/-!
# Measurability, stationarity and independence of the coarse-grained matrices

The coarse-grained matrices on a lattice cube are measurable functions of the conductances; under a
translation-invariant law their expectations do not depend on the position of the cube; under a
finite range of dependence the matrices of cubes far apart are independent; and conductances that
are almost surely positive have an everywhere positive measurable modification with the same law.
-/

universe u

open MeasureTheory ProbabilityTheory Filter Topology LatticeProb Matrix
open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- **Measurability for every cube** `z + {0,…,L}^d`, `z` and `L` arbitrary, from
`measurable_coarseAR` (`measurable_triadicA` is the case `z = 0`, `L = 3^n`, deduced in the same
way; the general case is needed for the translated children and for cubes of every side in
`p:coarse`). Entrywise, since `Matrix` has no `MeasurableSpace`. -/

theorem measurable_coarseA_cube {Ω : Type*} [MeasurableSpace Ω] {c : Ω → Edge d → ℝ}
    (hcm : ∀ e, Measurable fun ω => c ω e) (hc : ∀ ω e, 0 < c ω e) (z : Site d) (L : ℕ)
    (i j : Fin d) : Measurable fun ω => coarseA (c ω) z L (fun e _ => hc ω e) i j := by
  have h1 : Measurable fun ω => (fun e : edgesOf z L => c ω e.1) :=
    measurable_pi_lambda _ fun e => hcm e.1
  have h2 := (measurable_coarseAR z L i j).comp h1
  have h3 : (fun ω => coarseA (c ω) z L (fun e _ => hc ω e) i j) =
      fun ω => coarseAR z L (fun e : edgesOf z L => c ω e.1) i j := by
    funext ω
    rw [coarseA_eq_coarseAR]
  rw [h3]
  exact h2

/-- **Measurability of `B_□` for every cube** `z + {0,…,L}^d`, `z` and `L` arbitrary
(`measurable_triadicB` only covers `z = 0`, `L = 3^n`). Entrywise, since `Matrix` has no
`MeasurableSpace`. -/

theorem measurable_coarseB_cube {Ω : Type*} [MeasurableSpace Ω] {c : Ω → Edge d → ℝ}
    (hcm : ∀ e, Measurable fun ω => c ω e) (hc : ∀ ω e, 0 < c ω e) (z : Site d) (L : ℕ)
    (i j : Fin d) : Measurable fun ω => coarseB (c ω) z L (fun e _ => hc ω e) i j := by
  have h1 : Measurable fun ω => (fun e : edgesOf z L => c ω e.1) :=
    measurable_pi_lambda _ fun e => hcm e.1
  have h2 := (measurable_coarseBR z L i j).comp h1
  have h3 : (fun ω => coarseB (c ω) z L (fun e _ => hc ω e) i j) =
      fun ω => coarseBR z L (fun e : edgesOf z L => c ω e.1) i j := by
    funext ω
    rw [coarseB_eq_coarseBR]
  rw [h3]
  exact h2

/-- **Stationarity of the laws of `(A_□, B_□)` under translations of the cube.** For every
measurable functional `F` of the pair of matrices (entrywise σ-algebra), the expected value of
`F(A_{z+□}, B_{z+□})` does not depend on `z`. Route: `coarseA_translate`/`coarseB_translate`,
then `lintegral_shift_eq_of_edgeShiftStationary` with
`Φ ξ = F (coarseAR 0 L ξ|, coarseBR 0 L ξ|)`, measurable by `measurable_coarseAR/BR`. -/

theorem lintegral_coarse_shift {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Ω → Edge d → ℝ} (hc : ∀ ω e, 0 < c ω e) (hcm : ∀ e, Measurable fun ω => c ω e)
    (hst : IsEdgeShiftStationary (μ.map c)) (z : Site d) (L : ℕ)
    {F : (Fin d → Fin d → ℝ) × (Fin d → Fin d → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F (coarseA (c ω) z L (fun e _ => hc ω e), coarseB (c ω) z L (fun e _ => hc ω e)) ∂μ =
      ∫⁻ ω, F (coarseA (c ω) 0 L (fun e _ => hc ω e),
        coarseB (c ω) 0 L (fun e _ => hc ω e)) ∂μ := by
  have hmeas : Measurable fun ξ : Edge d → ℝ =>
      F ((coarseAR 0 L (fun e : edgesOf 0 L => ξ e.1) : Fin d → Fin d → ℝ),
        (coarseBR 0 L (fun e : edgesOf 0 L => ξ e.1) : Fin d → Fin d → ℝ)) := by
    have hr : Measurable fun ξ : Edge d → ℝ => (fun e : edgesOf 0 L => ξ e.1) :=
      measurable_pi_lambda _ fun e => measurable_pi_apply e.1
    refine hF.comp (Measurable.prodMk ?_ ?_)
    · exact measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j =>
        (measurable_coarseAR 0 L i j).comp hr
    · exact measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j =>
        (measurable_coarseBR 0 L i j).comp hr
  have key := lintegral_shift_eq_of_edgeShiftStationary hcm hst z hmeas
  have hL : ∀ ω, F (coarseA (c ω) z L (fun e _ => hc ω e),
      coarseB (c ω) z L (fun e _ => hc ω e)) =
      F ((coarseAR 0 L (fun e : edgesOf 0 L => shiftEdgeField z (c ω) e.1) :
          Fin d → Fin d → ℝ),
        (coarseBR 0 L (fun e : edgesOf 0 L => shiftEdgeField z (c ω) e.1) :
          Fin d → Fin d → ℝ)) := by
    intro ω
    have h1 : coarseA (c ω) z L (fun e _ => hc ω e) =
        coarseAR 0 L (fun e : edgesOf 0 L => shiftEdgeField z (c ω) e.1) := by
      rw [coarseA_translate (c ω) (hc ω) z L, coarseA_eq_coarseAR]
    have h2 : coarseB (c ω) z L (fun e _ => hc ω e) =
        coarseBR 0 L (fun e : edgesOf 0 L => shiftEdgeField z (c ω) e.1) := by
      rw [coarseB_translate (c ω) (hc ω) z L, coarseB_eq_coarseBR]
    exact congrArg F (Prod.ext h1 h2)
  have hR : ∀ ω, F (coarseA (c ω) 0 L (fun e _ => hc ω e),
      coarseB (c ω) 0 L (fun e _ => hc ω e)) =
      F ((coarseAR 0 L (fun e : edgesOf 0 L => c ω e.1) : Fin d → Fin d → ℝ),
        (coarseBR 0 L (fun e : edgesOf 0 L => c ω e.1) : Fin d → Fin d → ℝ)) := by
    intro ω
    have h1 : coarseA (c ω) 0 L (fun e _ => hc ω e) =
        coarseAR 0 L (fun e : edgesOf 0 L => c ω e.1) := coarseA_eq_coarseAR _ _ _ _
    have h2 : coarseB (c ω) 0 L (fun e _ => hc ω e) =
        coarseBR 0 L (fun e : edgesOf 0 L => c ω e.1) := coarseB_eq_coarseBR _ _ _ _
    exact congrArg F (Prod.ext h1 h2)
  calc _ = ∫⁻ ω, F ((coarseAR 0 L (fun e : edgesOf 0 L => shiftEdgeField z (c ω) e.1) :
          Fin d → Fin d → ℝ),
        (coarseBR 0 L (fun e : edgesOf 0 L => shiftEdgeField z (c ω) e.1) :
          Fin d → Fin d → ℝ)) ∂μ := lintegral_congr hL
    _ = _ := key
    _ = _ := lintegral_congr fun ω => (hR ω).symm

/-- **Independence of far-apart cubes under a finite range.** If the cubes
`z_k + {0,…,L}^d`, `k < n`, have edges at pairwise `ℓ^∞` distance greater than `R`, the pairs
`(A_{z_k+□}, B_{z_k+□})` are independent. Route: `FiniteRange R μ c` for the families of edges
`E_k = edgesOf (z k) L` gives `iIndepFun` of the restrictions; compose with the measurable maps
`ξ ↦ (coarseAR (z k) L ξ, coarseBR (z k) L ξ)` (`iIndepFun.comp`, `measurable_coarseAR/BR`), and
use `coarseA_eq_coarseAR`. -/

theorem iIndepFun_coarse_of_far {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {c : Ω → Edge d → ℝ} (hc : ∀ ω e, 0 < c ω e)
    {R : ℝ} (hfr : FiniteRange R μ c) {n : ℕ}
    (z : Fin n → Site d) (L : ℕ)
    (hfar : PairwiseFar R fun k => (↑(edgesOf (z k) L) : Set (Edge d))) :
    iIndepFun (fun (k : Fin n) (ω : Ω) (i j : Fin d) =>
      (coarseA (c ω) (z k) L (fun e _ => hc ω e) i j,
        coarseB (c ω) (z k) L (fun e _ => hc ω e) i j)) μ := by
  have h := hfr n (fun k => (↑(edgesOf (z k) L) : Set (Edge d))) hfar
  have hg : ∀ k : Fin n, Measurable fun ξ : (↑(edgesOf (z k) L) : Set (Edge d)) → ℝ =>
      fun i j : Fin d => (coarseAR (z k) L (fun e : edgesOf (z k) L => ξ ⟨e.1, e.2⟩) i j,
        coarseBR (z k) L (fun e : edgesOf (z k) L => ξ ⟨e.1, e.2⟩) i j) := by
    intro k
    have hr : Measurable fun ξ : (↑(edgesOf (z k) L) : Set (Edge d)) → ℝ =>
        (fun e : edgesOf (z k) L => ξ ⟨e.1, e.2⟩) :=
      measurable_pi_lambda _ fun e => measurable_pi_apply _
    exact measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j =>
      ((measurable_coarseAR (z k) L i j).comp hr).prodMk ((measurable_coarseBR (z k) L i j).comp hr)
  have h2 := h.comp (fun k ξ => fun i j : Fin d =>
    (coarseAR (z k) L (fun e : edgesOf (z k) L => ξ ⟨e.1, e.2⟩) i j,
      coarseBR (z k) L (fun e : edgesOf (z k) L => ξ ⟨e.1, e.2⟩) i j)) hg
  refine h2.congr fun k => Filter.Eventually.of_forall fun ω => ?_
  funext i j
  simp only [Function.comp]
  rw [coarseA_eq_coarseAR, coarseB_eq_coarseBR]

/-- **A positive, everywhere-defined modification.** Under (H1) the `c_R` are only almost
surely positive (`0^{-P} = ∞`), whereas `finite_range_rate` needs positivity at every `ω`.
Note: `triadicA` has no value off the positive cone. The modification `c' = c` where
`c > 0` at all edges, `1` elsewhere, is measurable and a.s. equal to `c`. (Countably many edges;
`ae_pos_of_momentBound`.) -/

theorem exists_pos_modification {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Ω → Edge d → ℝ} (hcm : ∀ e, Measurable fun ω => c ω e) {M q : ℝ} (hq : 0 < q)
    (hmom : MomentBound μ c M q) :
    ∃ c' : Ω → Edge d → ℝ, (∀ ω e, 0 < c' ω e) ∧ (∀ e, Measurable fun ω => c' ω e) ∧
      ∀ᵐ ω ∂μ, c' ω = c ω := by
  classical
  have hpos : ∀ᵐ ω ∂μ, ∀ e : Edge d, 0 < c ω e :=
    ae_all_iff.2 fun e => ae_pos_of_momentBound hmom hq e (hcm e).aemeasurable
  have hS : MeasurableSet {ω | ∀ e : Edge d, 0 < c ω e} := by
    have : {ω | ∀ e : Edge d, 0 < c ω e} = ⋂ e : Edge d, {ω | 0 < c ω e} := by
      ext ω; simp
    rw [this]
    exact MeasurableSet.iInter fun e => measurableSet_lt measurable_const (hcm e)
  refine ⟨fun ω => if ∀ e : Edge d, 0 < c ω e then c ω else fun _ => 1, ?_, ?_, ?_⟩
  · intro ω e
    by_cases h : ∀ e : Edge d, 0 < c ω e
    · show 0 < (if ∀ e : Edge d, 0 < c ω e then c ω else fun _ => 1) e
      rw [if_pos h]
      exact h e
    · show 0 < (if ∀ e : Edge d, 0 < c ω e then c ω else fun _ => 1) e
      rw [if_neg h]
      exact one_pos
  · intro e
    have h1 : Measurable fun ω => if ∀ e : Edge d, 0 < c ω e then c ω e else (1 : ℝ) :=
      Measurable.ite hS (hcm e) measurable_const
    convert h1 using 1
    funext ω
    beta_reduce
    by_cases h : ∀ e : Edge d, 0 < c ω e
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
  · filter_upwards [hpos] with ω hω
    rw [if_pos hω]

end LatticeHC

end
