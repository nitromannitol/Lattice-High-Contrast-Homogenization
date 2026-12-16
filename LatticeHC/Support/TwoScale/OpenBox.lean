import LatticeHC.Model.Lattice

/-!
# The size of the open box

The open box `openBox d L = (0, L)^d ∩ ℤ^d` has `(L − 1)^d` sites, hence at most `L^d`, and it is
empty for `L = 0` as soon as `d ≥ 1`. These facts are shared by the pair sums on the box, the
Riemann sums and the measurability guards.
-/

open LatticeProb

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- For `d ≥ 1` the open box of side `0` is empty: the coordinate interval `(0, 0)` has no
integer. -/
theorem openBox_zero (hd : 1 ≤ d) : openBox d 0 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  rw [openBox, Fintype.mem_piFinset] at hx
  have h := Finset.mem_Ioo.mp (hx ⟨0, by omega⟩)
  omega

/-- The open box has `(L - 1)^d` sites. -/
theorem card_openBox_eq_pred_pow (L : ℕ) : (openBox d L).card = (L - 1) ^ d := by
  rw [openBox, Fintype.card_piFinset]
  simp only [Int.card_Ioo, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  omega

/-- The open box has at most `L ^ d` sites. -/
theorem card_openBox_le_pow (L : ℕ) : (openBox d L).card ≤ L ^ d := by
  rw [card_openBox_eq_pred_pow]
  exact Nat.pow_le_pow_left (Nat.sub_le L 1) d

end LatticeHC

end
