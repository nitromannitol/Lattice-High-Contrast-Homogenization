import LatticeHC.Support.Lattice.Subdivision

/-!
# The children's cutoff values

If `ψ ≥ 0` has vertex average `1` on
`{0, …, mN}^d` and is within `η` of `ψ_y` on the vertices of each child, then `avg_y ψ_y ≥ 2^{-d} −
η`, because the children cover the cube and `(mN + 1)/((m + 1)N) ≥ 1/2`.
-/

open LatticeProb

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- A nonnegative function summed over the cube `{0, …, m N}^d` is at most the sum, over the
children, of its sums over the child cubes, since the children cover the cube. -/
theorem sum_latticeCube_le_sum_children (m N : ℕ) (hN : 1 ≤ N) (ψ : Site d → ℝ)
    (hψ0 : ∀ x, 0 ≤ ψ x) :
    ∑ x ∈ latticeCube (0 : Site d) (m * N), ψ x ≤
      ∑ y ∈ Fintype.piFinset (fun _ : Fin d => Finset.range N),
        ∑ x ∈ latticeCube (fun i => (m : ℤ) * (y i : ℤ)) m, ψ x := by
  classical
  calc ∑ x ∈ latticeCube (0 : Site d) (m * N), ψ x
      ≤ ∑ x ∈ latticeCube (0 : Site d) (m * N),
          ∑ y ∈ Fintype.piFinset (fun _ : Fin d => Finset.range N),
            if x ∈ latticeCube (fun i => (m : ℤ) * (y i : ℤ)) m then ψ x else 0 := by
        refine Finset.sum_le_sum fun x hx => ?_
        obtain ⟨y, hy, hxy⟩ := exists_child_cube_of_mem_latticeCube m N hN hx
        calc ψ x = if x ∈ latticeCube (fun i => (m : ℤ) * (y i : ℤ)) m then ψ x else 0 :=
              (if_pos hxy).symm
          _ ≤ _ := Finset.single_le_sum
              (f := fun y : Fin d → ℕ =>
                if x ∈ latticeCube (fun i => (m : ℤ) * (y i : ℤ)) m then ψ x else 0)
              (fun y _ => by split_ifs <;> simp [hψ0]) hy
    _ = ∑ y ∈ Fintype.piFinset (fun _ : Fin d => Finset.range N),
          ∑ x ∈ latticeCube (0 : Site d) (m * N),
            if x ∈ latticeCube (fun i => (m : ℤ) * (y i : ℤ)) m then ψ x else 0 :=
        Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun y _ => by
        rw [Finset.sum_ite_mem]
        exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
          (fun i _ _ => hψ0 i)

/-- The cube `z + {0, …, L}^d` has `(L + 1)^d` sites. -/
theorem card_latticeCube_real (z : Site d) (L : ℕ) :
    ((latticeCube z L).card : ℝ) = ((L : ℝ) + 1) ^ d := by
  rw [latticeCube, card_qbox]
  push_cast
  rfl

/-- **The children's cutoff values have average at least `2^{-d} − η`**: if `ψ ≥ 0` has vertex
average `1` on `□ = {0, …, mN}^d` and differs by at most `η` from `ψ_y` on the vertices of the child
`m y + {0, …, m}^d`, then `avg_y ψ_y ≥ 2^{-d} − η`. The children cover `□`, so
`(mN + 1)^d ≤ (m + 1)^d Σ_y (ψ_y + η)`, and `(mN + 1)/((m + 1)N) ≥ 1/2`. -/
theorem avg_children_cutoff_ge (m N : ℕ) (hm : 1 ≤ m) (hN : 1 ≤ N) (ψ : Site d → ℝ)
    (ψc : (Fin d → ℕ) → ℝ) (η : ℝ) (hψ0 : ∀ x, 0 ≤ ψ x)
    (hψ1 : ((latticeCube (0 : Site d) (m * N)).card : ℝ)⁻¹ *
      ∑ x ∈ latticeCube (0 : Site d) (m * N), ψ x = 1)
    (hψ : ∀ y ∈ Fintype.piFinset (fun _ : Fin d => Finset.range N),
      ∀ x ∈ latticeCube (fun i => (m : ℤ) * (y i : ℤ)) m, |ψ x - ψc y| ≤ η) :
    (1 / 2 : ℝ) ^ d - η ≤
      ((N : ℝ) ^ d)⁻¹ * ∑ y ∈ Fintype.piFinset (fun _ : Fin d => Finset.range N), ψc y := by
  classical
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hcardP : ((Fintype.piFinset (fun _ : Fin d => Finset.range N)).card : ℝ) = (N : ℝ) ^ d := by
    rw [Fintype.card_piFinset]
    simp
  have hcardQ := card_latticeCube_real (0 : Site d) (m * N)
  have hQpos : (0 : ℝ) < (((m * N : ℕ) : ℝ) + 1) ^ d := by positivity
  rw [hcardQ, inv_mul_eq_one₀ hQpos.ne'] at hψ1
  have key : (((m * N : ℕ) : ℝ) + 1) ^ d ≤ ((m : ℝ) + 1) ^ d *
      (∑ y ∈ Fintype.piFinset (fun _ : Fin d => Finset.range N), ψc y + (N : ℝ) ^ d * η) := by
    calc (((m * N : ℕ) : ℝ) + 1) ^ d
        = ∑ x ∈ latticeCube (0 : Site d) (m * N), ψ x := hψ1
      _ ≤ ∑ y ∈ Fintype.piFinset (fun _ : Fin d => Finset.range N),
            ∑ x ∈ latticeCube (fun i => (m : ℤ) * (y i : ℤ)) m, ψ x :=
          sum_latticeCube_le_sum_children m N hN ψ hψ0
      _ ≤ ∑ y ∈ Fintype.piFinset (fun _ : Fin d => Finset.range N),
            ((m : ℝ) + 1) ^ d * (ψc y + η) := by
          refine Finset.sum_le_sum fun y hy => ?_
          calc ∑ x ∈ latticeCube (fun i => (m : ℤ) * (y i : ℤ)) m, ψ x
              ≤ ∑ x ∈ latticeCube (fun i => (m : ℤ) * (y i : ℤ)) m, (ψc y + η) :=
                Finset.sum_le_sum fun x hx => by
                  have := (abs_le.1 (hψ y hy x hx)).2
                  linarith
            _ = _ := by
                rw [Finset.sum_const, nsmul_eq_mul, card_latticeCube_real]
      _ = _ := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcardP]
  have hfrac : ((N : ℝ) / 2) ^ d ≤ (((m : ℝ) * N + 1) / ((m : ℝ) + 1)) ^ d := by
    apply pow_le_pow_left₀ (by positivity)
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  rw [div_pow, div_pow] at hfrac
  have hm1 : (0 : ℝ) < ((m : ℝ) + 1) ^ d := by positivity
  have hNpos : (0 : ℝ) < (N : ℝ) ^ d := by positivity
  have h3 : (N : ℝ) ^ d / 2 ^ d ≤
      ∑ y ∈ Fintype.piFinset (fun _ : Fin d => Finset.range N), ψc y + (N : ℝ) ^ d * η := by
    refine hfrac.trans ?_
    rw [div_le_iff₀ hm1]
    push_cast at key
    linarith
  have h4 := mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 hNpos.le)
  have e1 : ((N : ℝ) ^ d)⁻¹ * ((N : ℝ) ^ d / 2 ^ d) = (1 / 2 : ℝ) ^ d := by
    rw [one_div, inv_pow]
    field_simp
  rw [mul_add, e1, inv_mul_cancel_left₀ hNpos.ne'] at h4
  linarith

end LatticeHC

end
