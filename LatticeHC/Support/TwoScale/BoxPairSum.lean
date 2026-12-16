import LatticeHC.Model.Conductance
import LatticeHC.Model.Lattice
import LatticeHC.Support.TwoScale.OpenBox

/-!
# A lattice pair sum on the box

Step 3 of the proof of `e:general-dirichlet` and `e:general-bracket`: for `d ≥ 3`,
`Σ_{x, y ∈ {1, …, L−1}^d} (1 + |x − y|)^{4−2d} ≤ C L^{d+1}`: for fixed `x` the sum over `y` is at
most a radial box sum whose shells contribute `(1 + k)^{3−d} ≤ 1` each. The shell sum and the pair
sum are proved for a general exponent `s`, from a bound on the shell contributions and on the box
sum respectively, so that the same two lemmas serve every exponent.
-/

open LatticeProb

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- The difference of two sites of the open box lies in the box `{|z|_∞ ≤ L}`. -/
theorem sub_mem_boxFinset_of_mem_openBox {L : ℕ} {x y : Site d} (hx : x ∈ openBox d L)
    (hy : y ∈ openBox d L) : x - y ∈ boxFinset (0 : Site d) L := by
  rw [openBox, Fintype.mem_piFinset] at hx hy
  rw [mem_boxFinset_zero_iff, supNorm_le_iff]
  intro i
  have h1 := Finset.mem_Ioo.mp (hx i)
  have h2 := Finset.mem_Ioo.mp (hy i)
  rw [abs_le]
  simp only [Pi.sub_apply]
  constructor <;> omega

/-- **The shell sum for a general exponent**: for `d ≥ 1`, `s ≤ 0` and a bound `B` on
`(1 + k)^(d − 1 + s)` for `1 ≤ k ≤ L`, the sum of `(1 + |z|)^s` over the box `{|z|_∞ ≤ L}` is at
most `1 + 2 d 3^(d-1) B L`: the sup-norm shells have `≤ 2 d (2k + 1)^(d-1)` sites, with
`(2k + 1)^(d-1) ≤ 3^(d-1) (1 + k)^(d-1)`, and the weight is `(1 + k)^s`, so each shell
contributes at most `2 d 3^(d-1) (1 + k)^(d − 1 + s) ≤ 2 d 3^(d-1) B`. -/
theorem sum_boxFinset_rpow_le_of_shell (hd : 1 ≤ d) {s : ℝ} (hs : s ≤ 0) {L : ℕ} {B : ℝ}
    (hB : ∀ k ∈ Finset.Icc 1 L, (1 + (k : ℝ)) ^ ((d : ℝ) - 1 + s) ≤ B) :
    ∑ z ∈ boxFinset (0 : Site d) L, (1 + euclidNorm z) ^ s ≤
      1 + L * (2 * (d : ℝ) * 3 ^ (d - 1) * B) := by
  have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub hd]
    simp
  have step1 : ∑ z ∈ boxFinset (0 : Site d) L, (1 + euclidNorm z) ^ s ≤
      ∑ z ∈ boxFinset (0 : Site d) L, (1 + (supNorm z : ℝ)) ^ s :=
    Finset.sum_le_sum fun z _ =>
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [supNorm_le_euclidNorm z]) hs
  have step2 := sum_box_radial_le (d := d) (fun k : ℕ => (1 + (k : ℝ)) ^ s)
    (fun k => by positivity) L
  have hterm : ∀ k ∈ Finset.Icc 1 L,
      2 * (d : ℝ) * (2 * (k : ℝ) + 1) ^ (d - 1) * (1 + (k : ℝ)) ^ s ≤
        2 * (d : ℝ) * 3 ^ (d - 1) * B := by
    intro k hk
    have hk0 : (0 : ℝ) < 1 + (k : ℝ) := by positivity
    have hstep : (2 * (k : ℝ) + 1) ^ (d - 1) ≤ 3 ^ (d - 1) * (1 + (k : ℝ)) ^ (d - 1) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) _
    have hrw : (1 + (k : ℝ)) ^ (d - 1) * (1 + (k : ℝ)) ^ s =
        (1 + (k : ℝ)) ^ ((d : ℝ) - 1 + s) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hk0, hd1]
    have hnn : (0 : ℝ) ≤ (1 + (k : ℝ)) ^ s := by positivity
    calc 2 * (d : ℝ) * (2 * (k : ℝ) + 1) ^ (d - 1) * (1 + (k : ℝ)) ^ s
        ≤ 2 * (d : ℝ) * (3 ^ (d - 1) * (1 + (k : ℝ)) ^ (d - 1)) * (1 + (k : ℝ)) ^ s := by
          refine mul_le_mul_of_nonneg_right ?_ hnn
          exact mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = 2 * (d : ℝ) * 3 ^ (d - 1) *
            ((1 + (k : ℝ)) ^ (d - 1) * (1 + (k : ℝ)) ^ s) := by ring
      _ ≤ 2 * (d : ℝ) * 3 ^ (d - 1) * B := by
          rw [hrw]
          exact mul_le_mul_of_nonneg_left (hB k hk) (by positivity)
  have hsum : ∑ k ∈ Finset.Icc 1 L,
      2 * (d : ℝ) * (2 * (k : ℝ) + 1) ^ (d - 1) * (1 + (k : ℝ)) ^ s ≤
        L * (2 * (d : ℝ) * 3 ^ (d - 1) * B) := by
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    simp
  have h0 : (1 + ((0 : ℕ) : ℝ)) ^ s = 1 := by simp
  rw [h0] at step2
  linarith

/-- For `d ≥ 3` and `L ≥ 1`, the sum of `(1 + |z|)^(4 − 2d)` over the box `{|z|_∞ ≤ L}` is at most
`(1 + 2 d 3^(d-1)) L`: for the exponent `s = 4 − 2d` each shell of `sum_boxFinset_rpow_le_of_shell`
has weight `(1 + k)^(3 - d) ≤ 1`, so the bound `B` is `1`. -/
theorem sum_boxFinset_rpow_le (hd : 3 ≤ d) {L : ℕ} (hL : 1 ≤ L) :
    ∑ z ∈ boxFinset (0 : Site d) L, (1 + euclidNorm z) ^ (4 - 2 * (d : ℝ)) ≤
      (1 + 2 * (d : ℝ) * 3 ^ (d - 1)) * L := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hB : ∀ k ∈ Finset.Icc 1 L,
      (1 + (k : ℝ)) ^ ((d : ℝ) - 1 + (4 - 2 * (d : ℝ))) ≤ 1 := by
    intro k _
    have hexp : (d : ℝ) - 1 + (4 - 2 * (d : ℝ)) = 3 - (d : ℝ) := by ring
    rw [hexp]
    exact Real.rpow_le_one_of_one_le_of_nonpos
      (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) (by linarith)
  have h := sum_boxFinset_rpow_le_of_shell (d := d) (by omega) (by linarith) hB
  linarith

/-- **The pair sum on the box for a general exponent**: if the sum of `(1 + |z|)^s` over the box
`{|z|_∞ ≤ L}` is at most `B`, then `Σ_{x, y ∈ openBox d L} (1 + |x − y|)^s ≤ L^d B`: for fixed `x`
the differences `x − y` are distinct points of the box, and there are at most `L^d` sites `x`. -/
theorem sum_openBox_pair_rpow_le_pow_mul (s : ℝ) {L : ℕ} {B : ℝ}
    (hbox : ∑ z ∈ boxFinset (0 : Site d) L, (1 + euclidNorm z) ^ s ≤ B) :
    ∑ x ∈ openBox d L, ∑ y ∈ openBox d L, (1 + euclidNorm (x - y)) ^ s ≤ (L : ℝ) ^ d * B := by
  have hnn : ∀ z : Site d, 0 ≤ (1 + euclidNorm z) ^ s := fun z =>
    Real.rpow_nonneg (by linarith [euclidNorm_nonneg z]) _
  have hB0 : 0 ≤ B := (Finset.sum_nonneg fun z _ => hnn z).trans hbox
  have hinner : ∀ x ∈ openBox d L, ∑ y ∈ openBox d L, (1 + euclidNorm (x - y)) ^ s ≤ B := by
    intro x hx
    calc ∑ y ∈ openBox d L, (1 + euclidNorm (x - y)) ^ s
        = ∑ z ∈ (openBox d L).image (fun y => x - y), (1 + euclidNorm z) ^ s := by
          rw [Finset.sum_image]
          intro a _ b _ hab
          exact sub_right_injective hab
      _ ≤ ∑ z ∈ boxFinset (0 : Site d) L, (1 + euclidNorm z) ^ s := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun z _ _ => hnn z
          intro z hz
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
          exact sub_mem_boxFinset_of_mem_openBox hx hy
      _ ≤ B := hbox
  calc ∑ x ∈ openBox d L, ∑ y ∈ openBox d L, (1 + euclidNorm (x - y)) ^ s
      ≤ ∑ _x ∈ openBox d L, B := Finset.sum_le_sum hinner
    _ = ((openBox d L).card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (L : ℝ) ^ d * B := by
        have h : ((openBox d L).card : ℝ) ≤ (L : ℝ) ^ d := by
          exact_mod_cast card_openBox_le_pow L
        exact mul_le_mul_of_nonneg_right h hB0

/-- **A lattice pair sum on the box** (Step 3 of the proof of `e:general-dirichlet` and
`e:general-bracket`): for `d ≥ 3` there is `C` with
`Σ_{x, y ∈ {1, …, L−1}^d} (1 + |x − y|)^{4−2d} ≤ C L^{d+1}`: for fixed `x` the sum over `y` is at
most `Σ_{k ≤ dL} #{z : |z|_∞ = k} (1 + k)^{4−2d} ≤ C Σ_{k ≤ dL} (1 + k)^{3−d} ≤ C' L`
(`|z|₂ ≥ |z|_∞`, the exponent is negative, and `3 − d ≤ 0`), which is
`sum_openBox_pair_rpow_le_pow_mul` applied to `sum_boxFinset_rpow_le`. -/
theorem exists_sum_openBox_pair_rpow_le (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℕ,
      ∑ x ∈ openBox d L, ∑ y ∈ openBox d L, (1 + euclidNorm (x - y)) ^ (4 - 2 * (d : ℝ)) ≤
        C * (L : ℝ) ^ (d + 1) := by
  refine ⟨1 + 2 * (d : ℝ) * 3 ^ (d - 1), by positivity, fun L => ?_⟩
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp [openBox_zero (by omega : 1 ≤ d)]
  · calc ∑ x ∈ openBox d L, ∑ y ∈ openBox d L, (1 + euclidNorm (x - y)) ^ (4 - 2 * (d : ℝ))
        ≤ (L : ℝ) ^ d * ((1 + 2 * (d : ℝ) * 3 ^ (d - 1)) * L) :=
          sum_openBox_pair_rpow_le_pow_mul _ (sum_boxFinset_rpow_le hd hL)
      _ = (1 + 2 * (d : ℝ) * 3 ^ (d - 1)) * (L : ℝ) ^ (d + 1) := by ring

end LatticeHC

end
