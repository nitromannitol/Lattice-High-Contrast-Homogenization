import Mathlib

/-!
# Counting maps without singleton fibers

The maps `Fin (2m) → ι` none of whose fibers has
exactly one element number at most `m^{2m} |ι|^m`, since such a map takes at most `m` values and so
factors through `Fin m`.
-/

open Finset

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- A map without singleton fibers takes at most half as many values as its domain has points:
the fibers over the image partition the domain and each has at least two elements. -/
theorem two_mul_card_image_le_of_no_singleton_fiber {α ι : Type} [Fintype α] [DecidableEq ι]
    (f : α → ι) (hf : ∀ i : ι, (univ.filter fun j => f j = i).card ≠ 1) :
    2 * (univ.image f).card ≤ Fintype.card α := by
  have hsum := Finset.card_eq_sum_card_image f (univ : Finset α)
  have hle := Finset.card_nsmul_le_sum (univ.image f)
    (fun i => (univ.filter fun j => f j = i).card) 2 (by
      intro i hi
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hi
      have hpos : 0 < (univ.filter fun j' => f j' = f j).card :=
        Finset.card_pos.mpr ⟨j, by simp⟩
      have := hf (f j)
      omega)
  rw [smul_eq_mul, mul_comm] at hle
  rw [Finset.card_univ] at hsum
  exact hsum ▸ hle

/-- A map into a nonempty type whose image has at most `m` elements factors through `Fin m`. -/
theorem exists_factor_through_fin_of_card_image_le {α ι : Type} [Fintype α] [DecidableEq ι]
    [Nonempty ι] (f : α → ι) (m : ℕ) (hm : (univ.image f).card ≤ m) :
    ∃ (g : Fin m → ι) (h : α → Fin m), f = g ∘ h := by
  have hcard : Fintype.card (univ.image f) ≤ Fintype.card (Fin m) := by
    simpa using hm
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  refine ⟨Function.extend e (fun x => x.1) (fun _ => Classical.arbitrary ι),
    fun j => e ⟨f j, Finset.mem_image_of_mem f (Finset.mem_univ j)⟩, ?_⟩
  funext j
  simp only [Function.comp_apply]
  rw [e.injective.extend_apply]

/-- **Counting maps without singleton fibers**: there is `C_m` such that, for every finite type
`ι`, the maps `f : Fin (2m) → ι` none of whose fibers has exactly one element number at most
`C_m |ι|^m` (such a map takes at most `m` values; it is determined by its kernel partition of
`Fin (2m)` and the values on the blocks). -/
theorem exists_card_no_singleton_fiber_le (m : ℕ) :
    ∃ C : ℕ, ∀ (ι : Type) [Fintype ι] [DecidableEq ι],
      ((univ : Finset (Fin (2 * m) → ι)).filter
          (fun f => ∀ i : ι, (univ.filter fun j => f j = i).card ≠ 1)).card ≤
        C * Fintype.card ι ^ m := by
  refine ⟨m ^ (2 * m), fun ι _ _ => ?_⟩
  by_cases hι : Nonempty ι
  · have hsub : ((univ : Finset (Fin (2 * m) → ι)).filter
          (fun f => ∀ i : ι, (univ.filter fun j => f j = i).card ≠ 1)) ⊆
        (univ : Finset ((Fin m → ι) × (Fin (2 * m) → Fin m))).image
          (fun gh => gh.1 ∘ gh.2) := by
      intro f hf
      have hf' := (Finset.mem_filter.mp hf).2
      have h2 := two_mul_card_image_le_of_no_singleton_fiber f hf'
      rw [Fintype.card_fin] at h2
      obtain ⟨g, h, hgh⟩ := exists_factor_through_fin_of_card_image_le f m (by omega)
      exact Finset.mem_image.mpr ⟨(g, h), Finset.mem_univ _, hgh.symm⟩
    calc _ ≤ ((univ : Finset ((Fin m → ι) × (Fin (2 * m) → Fin m))).image
          (fun gh => gh.1 ∘ gh.2)).card := Finset.card_le_card hsub
      _ ≤ (univ : Finset ((Fin m → ι) × (Fin (2 * m) → Fin m))).card := Finset.card_image_le
      _ = m ^ (2 * m) * Fintype.card ι ^ m := by
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
          Fintype.card_fin, Fintype.card_fin, mul_comm]
  · have hempty : IsEmpty ι := not_nonempty_iff.mp hι
    have hN : Fintype.card ι = 0 := Fintype.card_eq_zero
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [Nat.mul_zero, Nat.pow_zero, Nat.one_mul]
      refine le_trans (Finset.card_le_card (Finset.subset_univ _)) ?_
      rw [Finset.card_univ, Fintype.card_fun, hN, Fintype.card_fin]
      simp
    · refine le_trans (Finset.card_le_card (Finset.subset_univ _)) ?_
      rw [Finset.card_univ, Fintype.card_fun, hN, Fintype.card_fin,
        zero_pow (by omega), zero_pow (by omega)]
      simp

end LatticeHC

end
