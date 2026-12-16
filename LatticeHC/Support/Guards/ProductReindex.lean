import Mathlib.Probability.Independence.InfinitePi

/-!
# An i.i.d. product measure is invariant under injective reindexing

If `ν` is a probability measure, the infinite product `⨂_{i : ι} ν` of countably or uncountably
many copies of `ν` is invariant under precomposition `ω ↦ ω ∘ f` by an injective reindexing
`f : ι → ι` of the index set. The proof is the instantiation of Mathlib's
`Measure.map_infinitePi_infinitePi_of_inj` at the constant family `fun _ => ν`.

The second statement lets a caller supply the reindexing through a different formula `g` that is
pointwise equal to the injective map `f`, without having to match definitional unfoldings.
-/

namespace LatticeHC

open MeasureTheory

noncomputable section

/-- An i.i.d. product measure is invariant under precomposition by an injective reindexing of
the index set. -/
theorem map_infinitePi_const_comp {ι α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] {f : ι → ι} (hf : Function.Injective f) :
    (Measure.infinitePi fun _ : ι => ν).map (fun ω i => ω (f i)) =
      Measure.infinitePi fun _ : ι => ν :=
  Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ι => ν) hf

/-- The invariance of an i.i.d. product measure under an injective reindexing, stated for a
reindexing `g` that agrees pointwise with an injective map `f`. -/
theorem map_infinitePi_const_comp_eq_self {ι α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] {f g : ι → ι} (hf : Function.Injective f)
    (hfg : ∀ i, g i = f i) :
    (Measure.infinitePi fun _ : ι => ν).map (fun ω i => ω (g i)) =
      Measure.infinitePi fun _ : ι => ν := by
  have hg : g = f := funext hfg
  subst hg
  exact map_infinitePi_const_comp ν hf

end

end LatticeHC
