import Mathlib.Probability.ProductMeasure

/-!
# A countable i.i.d. product gives full measure to "every coordinate lies in a full set"

Let `ν` be a probability measure on `α` and `S ⊆ α` a measurable set with `ν S = 1`. For a countable
index set `ι`, the i.i.d. product measure `μ = ⨂_{i : ι} ν` on `ι → α` gives full measure to the
event `{ω | ∀ i, ω i ∈ S}` that every coordinate lies in `S`. This is what makes, for instance, an
i.i.d. conductance field almost surely positive in every coordinate at once.

The proof is a countable union bound. Each coordinate marginal of `μ` is `ν`
(`Measure.infinitePi_map_eval`), so the event `{ω | ω i ∉ S}` is `μ`-null for each `i`. The
complement of the target event is the union over `i` of these null events, and a countable union
of null sets is null (`measure_iUnion_null`), which is exactly where countability of `ι` is used.
* The coordinate event `{ω | ω i ∉ S}` is `μ`-null.
* The complement of the target event is the union of the coordinate events.
* The target event has full measure, and holds almost everywhere.
-/

namespace LatticeHC

open MeasureTheory

open scoped ENNReal

noncomputable section

/-- The target event `{ω | ∀ i, ω i ∈ S}` is the intersection of the coordinate preimages of `S`,
hence measurable when `S` is and the index set is countable. -/
private theorem measurableSet_forall_mem {ι : Type*} [Countable ι] {α : Type*}
    [MeasurableSpace α] {S : Set α} (hS : MeasurableSet S) :
    MeasurableSet {ω : ι → α | ∀ i, ω i ∈ S} := by
  have h : {ω : ι → α | ∀ i, ω i ∈ S} = ⋂ i, (fun ω : ι → α => ω i) ⁻¹' S := by
    ext ω
    simp
  rw [h]
  exact MeasurableSet.iInter fun i : ι => measurable_pi_apply i hS

/-- Under an i.i.d. product measure, for each coordinate `i` the event `{ω | ω i ∉ S}` is null
when the one-coordinate measure of `S` is one. -/
private theorem infinitePi_const_coord_notMem_null {ι : Type*} {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] {S : Set α} (hS : MeasurableSet S) (hν : ν S = 1)
    (i : ι) :
    (Measure.infinitePi fun _ : ι => ν) {ω : ι → α | ω i ∉ S} = 0 := by
  have hSc : ν Sᶜ = 0 := (prob_compl_eq_zero_iff hS).2 hν
  have hpre : {ω : ι → α | ω i ∉ S} = (fun ω : ι → α => ω i) ⁻¹' Sᶜ := rfl
  rw [hpre, ← Measure.map_apply (measurable_pi_apply i) hS.compl,
    Measure.infinitePi_map_eval]
  exact hSc

/-- Under a countable i.i.d. product measure, the complement of the event that every coordinate lies
in a set of full one-coordinate measure is null. -/
private theorem infinitePi_const_compl_forall_mem_null {ι : Type*} [Countable ι] {α : Type*}
    [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] {S : Set α}
    (hS : MeasurableSet S) (hν : ν S = 1) :
    (Measure.infinitePi fun _ : ι => ν) {ω : ι → α | ∀ i, ω i ∈ S}ᶜ = 0 := by
  have h : {ω : ι → α | ∀ i, ω i ∈ S}ᶜ = ⋃ i, {ω : ι → α | ω i ∉ S} := by
    ext ω
    simp
  rw [h]
  exact measure_iUnion_null fun i => infinitePi_const_coord_notMem_null ν hS hν i

/-- Under a countable i.i.d. product measure, almost every point has all of its coordinates in a
set of full one-coordinate measure. -/
theorem infinitePi_const_forall_mem_eq_one {ι : Type*} [Countable ι] {α : Type*}
    [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] {S : Set α}
    (hS : MeasurableSet S) (hν : ν S = 1) :
    (Measure.infinitePi fun _ : ι => ν) {ω : ι → α | ∀ i, ω i ∈ S} = 1 :=
  (prob_compl_eq_zero_iff (measurableSet_forall_mem hS)).1
    (infinitePi_const_compl_forall_mem_null ν hS hν)

/-- The almost-everywhere form of the same statement. -/
theorem infinitePi_const_ae_forall_mem {ι : Type*} [Countable ι] {α : Type*}
    [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] {S : Set α}
    (hS : MeasurableSet S) (hν : ν S = 1) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ι => ν), ∀ i, ω i ∈ S :=
  mem_ae_iff.2 (infinitePi_const_compl_forall_mem_null ν hS hν)

end

end LatticeHC
