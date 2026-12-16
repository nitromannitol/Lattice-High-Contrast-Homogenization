import LatticeHC.Model
import LatticeHC.Support.AppendixA.CoarseDefs
import LatticeHC.Support.AppendixA.CoarseDuality
import LatticeHC.Support.AppendixA.CoarseFirstRecursion
import LatticeHC.Support.AppendixA.CoarseGeometricDecay
import LatticeHC.Support.AppendixA.CoarseMeasurable
import LatticeHC.Support.AppendixA.CoarseMomentBounds
import LatticeHC.Support.AppendixA.CoarseMomentFacts
import LatticeHC.Support.AppendixA.CoarsePermute
import LatticeHC.Support.AppendixA.CoarseReflect
import LatticeHC.Support.AppendixA.CoarseRestrictMeasurable
import LatticeHC.Support.AppendixA.CoarseSandwichNorm
import LatticeHC.Support.AppendixA.CoarseScaling
import LatticeHC.Support.AppendixA.CoarseSideRate
import LatticeHC.Support.AppendixA.CoarseTranslate
import LatticeHC.Support.AppendixA.CoefficientUpper
import LatticeHC.Support.AppendixA.CoefficientUpperB
import LatticeHC.Support.AppendixA.CorrectorField
import LatticeHC.Support.AppendixA.CubeTiling
import LatticeHC.Support.AppendixA.DiffusivityIdentification
import LatticeHC.Support.AppendixA.ExpectedCubeForms
import LatticeHC.Support.AppendixA.FaceWeight
import LatticeHC.Support.AppendixA.FiniteRangeTransfer
import LatticeHC.Support.AppendixA.HarmonicCoordinate
import LatticeHC.Support.AppendixA.HypMoments
import LatticeHC.Support.AppendixA.MeanProduct
import LatticeHC.Support.AppendixA.Sandwich

/-!
# Reduction of the finite-range decay to probability spaces in Type

The decay conclusion of `p:finite-range` for probability spaces in `Type` implies it in every
universe: everything depends only on the law of the conductances, so pass to the space of
positive conductance fields with the pushforward measure.
-/

universe u

open MeasureTheory ProbabilityTheory Filter Topology LatticeProb Matrix
open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- The positive conductances, a space in the lowest universe carrying the law of any positive
random conductance field. -/
abbrev PositiveConductances (d : ℕ) : Type := {x : Edge d → ℝ // ∀ e, 0 < x e}

/-- The map from a probability space to the positive conductances, sending `ω` to `c ω`. -/
def toPositiveConductances {Ω : Type*} (c : Ω → Edge d → ℝ) (hc : ∀ ω e, 0 < c ω e) (ω : Ω) :
    PositiveConductances d :=
  ⟨c ω, hc ω⟩

/-- The map `toPositiveConductances` is measurable when `c` is. -/
theorem measurable_toPositiveConductances {Ω : Type*} [MeasurableSpace Ω]
    {c : Ω → Edge d → ℝ} (hc : ∀ ω e, 0 < c ω e) (hcm : ∀ e, Measurable fun ω => c ω e) :
    Measurable (toPositiveConductances c hc) :=
  Measurable.subtype_mk (measurable_pi_iff.2 hcm)

/-- Independence of a finite family passes to the image measure: if the composites
`f i ∘ Φ` are independent under `μ`, then the `f i` are independent under `μ.map Φ`. -/
theorem iIndepFun_map_of_comp {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Fintype ι]
    {β : ι → Type*} [∀ i, MeasurableSpace (β i)] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Φ : Ω → Ω'} (hΦ : Measurable Φ) {f : ∀ i, Ω' → β i} (hf : ∀ i, Measurable (f i))
    (h : iIndepFun (fun i => f i ∘ Φ) μ) : iIndepFun f (μ.map Φ) := by
  haveI : IsProbabilityMeasure (μ.map Φ) := Measure.isProbabilityMeasure_map hΦ.aemeasurable
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => (hf i).aemeasurable)]
  have h1 := (iIndepFun_iff_map_fun_eq_pi_map
    (fun i => ((hf i).comp hΦ).aemeasurable)).1 h
  have h2 : (μ.map Φ).map (fun ω' i => f i ω') = μ.map (fun ω i => (f i ∘ Φ) ω) := by
    rw [Measure.map_map (measurable_pi_iff.2 hf) hΦ]
    rfl
  rw [h2, h1]
  congr 1
  ext i : 1
  rw [Measure.map_map (hf i) hΦ]

/-- The reduction of a finite-range law to the positive conductances. -/
theorem isFiniteRangeLaw_toPositiveConductances {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M R : ℝ} {c : Ω → Edge d → ℝ} (hc : ∀ ω e, 0 < c ω e)
    (hcm : ∀ e, Measurable fun ω => c ω e) (h : IsFiniteRangeLaw d M R μ c) :
    IsFiniteRangeLaw d M R (μ.map (toPositiveConductances c hc))
      (fun x : PositiveConductances d => x.1) := by
  have hΦ := measurable_toPositiveConductances hc hcm
  have hval : Measurable (fun x : PositiveConductances d => x.1) := measurable_subtype_coe
  have hlaw : (μ.map (toPositiveConductances c hc)).map (fun x : PositiveConductances d => x.1) =
      μ.map c := by
    rw [Measure.map_map hval hΦ]
    rfl
  obtain ⟨hst, hsym, hfr, hmom⟩ := h
  refine ⟨hlaw ▸ hst, hlaw ▸ hsym, ?_, ?_⟩
  · intro n E hE
    refine iIndepFun_map_of_comp hΦ (fun k => ?_) (hfr n E hE)
    exact measurable_pi_iff.2 fun e => (measurable_pi_apply (e : Edge d)).comp hval
  · intro e
    have hmeas : Measurable fun x : PositiveConductances d =>
        ENNReal.ofReal (x.1 e) ^ momentExp d + ENNReal.ofReal (x.1 e) ^ (-momentExp d) := by
      have h0 : Measurable fun x : PositiveConductances d => ENNReal.ofReal (x.1 e) :=
        ENNReal.measurable_ofReal.comp ((measurable_pi_apply e).comp hval)
      exact (h0.pow_const _).add (h0.pow_const _)
    rw [lintegral_map hmeas hΦ]
    exact hmom e

/-- **Reduction of the universe.** The decay statement for `Ω : Type` (where the external
`WeakNormInput` lives) gives it for `Ω : Type u`: everything depends only on the law of `c`, so
pass to `Ω' = {x : Edge d → ℝ // ∀ e, 0 < x e}` with `μ' = μ.map (fun ω => ⟨c ω, hc ω⟩)` and
`c' = Subtype.val`. Transfers: `IsFiniteRangeLaw` (the laws of `c` and `c'` agree, `iIndepFun`
passes to pushforwards via `iIndepFun_iff_map_fun_eq_pi_map`, the moments by `lintegral_map`), and
the means (`integral_map`, measurability on `Ω'` by `measurable_coarseA_cube` and
`measurable_coarseB_cube`; `triadicA c' (⟨c ω, _⟩) = triadicA c ω` by proof irrelevance). -/
theorem finite_range_decay_reduce (h : DecayConcl.{0} d) : DecayConcl.{u} d := by
  obtain ⟨κ, C₀, hκ0, hκ1, hM⟩ := h
  refine ⟨κ, C₀, hκ0, hκ1, fun M hM2 => ?_⟩
  obtain ⟨C, hC⟩ := hM M hM2
  refine ⟨C, fun R hR Ω _ μ _ c hc hcm hfr a b hab hbd ha hb n hn => ?_⟩
  have hΦ := measurable_toPositiveConductances hc hcm
  have hval : Measurable (fun x : PositiveConductances d => x.1) := measurable_subtype_coe
  haveI : IsProbabilityMeasure (μ.map (toPositiveConductances c hc)) :=
    Measure.isProbabilityMeasure_map hΦ.aemeasurable
  have hpos : ∀ (x : PositiveConductances d) e, 0 < x.1 e := fun x => x.2
  refine hC R hR (μ.map (toPositiveConductances c hc)) (fun x : PositiveConductances d => x.1)
    hpos (fun e => (measurable_pi_apply e).comp hval)
    (isFiniteRangeLaw_toPositiveConductances hc hcm hfr) a b ?_ hbd ha hb n hn
  intro k i j
  have hA := measurable_triadicA hval hpos k i j
  have hB := measurable_triadicB hval hpos k i j
  rw [integral_map hΦ.aemeasurable hA.aestronglyMeasurable,
    integral_map hΦ.aemeasurable hB.aestronglyMeasurable]
  exact hab k i j

end LatticeHC

end
