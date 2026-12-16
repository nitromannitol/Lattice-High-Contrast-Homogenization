import Mathlib.Probability.Independence.InfinitePi

/-!
# Restrictions of an i.i.d. product measure to disjoint blocks are independent

Let `ν` be a probability measure and `μ = ⨂_{i : ι} ν` the i.i.d. product measure on `ι → α`
with `ι` countable. If `E 0, …, E (n - 1)` are pairwise disjoint blocks of coordinates, then the
restrictions `ω ↦ ω|_{E k}` of the coordinate process to the blocks are independent random
variables under `μ`.

The proof is the characterisation route. By Mathlib's
`iIndepFun_iff_map_fun_eq_infinitePi_map`, independence is the identity
`μ.map (fun ω k e => ω e) = ⨂_k μ.map (fun ω (e : E k) => ω e)`. Each factor on the right is the
i.i.d. product on the block `E k`, by `Measure.map_infinitePi_infinitePi_of_inj`. The left side is
the image of the i.i.d. product on the sigma type `(k : Fin n) × E k` (again by
`Measure.map_infinitePi_infinitePi_of_inj`, which uses the injectivity hypothesis expressing that
the blocks are pairwise disjoint) under the currying equivalence, hence the iterated product by
`Measure.infinitePi_map_piCurry`.
-/

namespace LatticeHC

open MeasureTheory ProbabilityTheory

noncomputable section

/-- Under an i.i.d. product measure, the restrictions of the coordinate process to pairwise
disjoint blocks of coordinates are independent. Pairwise disjointness of the blocks `E k` is
expressed by the injectivity of the map `⟨k, e⟩ ↦ e` from the sigma type of the blocks to the
index set. -/
theorem iIndepFun_blocks_infinitePi {ι : Type*} [Countable ι] {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] {n : ℕ} (E : Fin n → Set ι)
    (hinj : Function.Injective (fun p : (k : Fin n) × (E k) => (p.2 : ι))) :
    iIndepFun (fun (k : Fin n) (ω : ι → α) (e : E k) => ω (e : ι))
      (Measure.infinitePi fun _ : ι => ν) := by
  have hmeas : ∀ k : Fin n, Measurable (fun (ω : ι → α) (e : E k) => ω (e : ι)) :=
    fun k => by fun_prop
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map hmeas]
  -- each factor on the right is the i.i.d. product on the block
  have hfac : ∀ k : Fin n,
      (Measure.infinitePi fun _ : ι => ν).map (fun (ω : ι → α) (e : E k) => ω (e : ι)) =
        Measure.infinitePi fun _ : E k => ν :=
    fun k => Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ι => ν)
      (f := (Subtype.val : E k → ι)) Subtype.val_injective
  -- the left side is the curried image of the i.i.d. product on the sigma type
  have hsig : (Measure.infinitePi fun _ : ι => ν).map
      (fun (ω : ι → α) (p : (k : Fin n) × (E k)) => ω (p.2 : ι)) =
        Measure.infinitePi fun _ : (k : Fin n) × (E k) => ν :=
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ι => ν)
      (f := fun p : (k : Fin n) × (E k) => (p.2 : ι)) hinj
  have hcurry : (MeasurableEquiv.piCurry (fun (k : Fin n) (_ : E k) => α)) ∘
      (fun (ω : ι → α) (p : (k : Fin n) × (E k)) => ω (p.2 : ι)) =
        fun (ω : ι → α) (k : Fin n) (e : E k) => ω (e : ι) := by
    funext ω k e
    rfl
  have hlhs : (Measure.infinitePi fun _ : ι => ν).map
      (fun (ω : ι → α) (k : Fin n) (e : E k) => ω (e : ι)) =
        Measure.infinitePi fun k : Fin n => Measure.infinitePi fun _ : E k => ν := by
    rw [← hcurry, ← Measure.map_map (MeasurableEquiv.measurable _) (by fun_prop), hsig]
    exact Measure.infinitePi_map_piCurry (X := fun (k : Fin n) (_ : E k) => α)
      (fun (k : Fin n) (_ : E k) => ν)
  rw [hlhs]
  exact (congrArg Measure.infinitePi (funext fun k => (hfac k).symm))

end

end LatticeHC
