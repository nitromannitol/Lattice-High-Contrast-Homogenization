import LatticeHC.Model.Coarse
import LatticeHC.Support.AppendixA.OptimizerPair
import LatticeHC.Support.Lattice.Membership

/-!
# The discrete maximum principle on a lattice cube

A function vanishing on the vertex boundary of `{0, …, L}^d` whose discrete Laplacian is at most
`K` in absolute value at the other vertices is at most `K L²/8` in absolute value on the cube, by
comparison with the barrier `K|x − x₀|²/(2d)`, whose discrete Laplacian is `−K`.
-/

open LatticeProb

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- The quadratic barrier `x ↦ Σ_i (x_i − L/2)²` of the cube `{0, …, L}^d`, the squared distance to
its centre. -/
def cubeBarrier (L : ℕ) (x : Site d) : ℝ := ∑ i, ((x i : ℝ) - (L : ℝ) / 2) ^ 2

/-- The barrier is nonnegative. -/
theorem cubeBarrier_nonneg (L : ℕ) (x : Site d) : 0 ≤ cubeBarrier L x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The barrier is at most `d L² / 4` on the cube `{0, …, L}^d`. -/
theorem cubeBarrier_le {L : ℕ} {x : Site d} (hx : x ∈ latticeCube (0 : Site d) L) :
    cubeBarrier L x ≤ d * (L : ℝ) ^ 2 / 4 := by
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      ((x i : ℝ) - (L : ℝ) / 2) ^ 2 ≤ (L : ℝ) ^ 2 / 4 := by
    intro i _
    obtain ⟨h1, h2⟩ := (mem_latticeCube_iff_coord 0 x L).1 hx i
    have ha : (0 : ℝ) ≤ (x i : ℝ) := by exact_mod_cast (by simpa using h1 : (0 : ℤ) ≤ x i)
    have hb : (x i : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by simpa using h2 : x i ≤ (L : ℤ))
    nlinarith [mul_nonneg ha (sub_nonneg.2 hb)]
  calc cubeBarrier L x ≤ ∑ _i : Fin d, (L : ℝ) ^ 2 / 4 := Finset.sum_le_sum hterm
    _ = d * (L : ℝ) ^ 2 / 4 := by simp [mul_div_assoc]

/-- The discrete Laplacian `Σ_i (2φ(x) − φ(x + e_i) − φ(x − e_i))` of the barrier is `−2d`. -/
theorem cubeBarrier_discreteLaplacian (L : ℕ) (x : Site d) :
    ∑ i, (2 * cubeBarrier L x - cubeBarrier L (x + unit i) - cubeBarrier L (x - unit i)) =
      -2 * (d : ℝ) := by
  have key : ∀ j : Fin d,
      2 * cubeBarrier L x - cubeBarrier L (x + unit j) - cubeBarrier L (x - unit j) = -2 := by
    intro j
    have h : cubeBarrier L (x + unit j) + cubeBarrier L (x - unit j) - 2 * cubeBarrier L x =
        ∑ i, (if i = j then (2 : ℝ) else 0) := by
      unfold cubeBarrier
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hij : i = j
      · subst hij
        simp only [unit, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same, if_true]
        push_cast
        ring
      · simp only [unit, Pi.add_apply, Pi.sub_apply, Pi.single_eq_of_ne hij, if_neg hij, add_zero,
          sub_zero]
        ring
    rw [Finset.sum_ite_eq'] at h
    simp only [Finset.mem_univ, if_true] at h
    linarith
  rw [Finset.sum_congr rfl fun j _ => key j]
  simp
  ring

/-- The discrete Laplacian is additive and homogeneous: the one of `v + c φ` is that of `v` plus
`c` times that of `φ`. -/
theorem discreteLaplacian_add_smul (v φ : Site d → ℝ) (c : ℝ) (x : Site d) :
    ∑ i, (2 * (v x + c * φ x) - (v (x + unit i) + c * φ (x + unit i)) -
        (v (x - unit i) + c * φ (x - unit i))) =
      ∑ i, (2 * v x - v (x + unit i) - v (x - unit i)) +
        c * ∑ i, (2 * φ x - φ (x + unit i) - φ (x - unit i)) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **Strict discrete maximum principle**: if the discrete Laplacian of `w` is negative at every
vertex of `{0, …, L}^d` off the vertex boundary, a maximum of `w` over the cube is attained on the
vertex boundary. -/
theorem exists_boundary_max_of_discreteLaplacian_neg (L : ℕ) (w : Site d → ℝ)
    (hneg : ∀ x ∈ latticeCube (0 : Site d) L, x ∉ vertexBoundary 0 L →
      ∑ i, (2 * w x - w (x + unit i) - w (x - unit i)) < 0) :
    ∃ y ∈ vertexBoundary (0 : Site d) L, ∀ x ∈ latticeCube (0 : Site d) L, w x ≤ w y := by
  have hne : (latticeCube (0 : Site d) L).Nonempty :=
    ⟨0, (mem_latticeCube_iff_coord 0 0 L).2 fun i => by simp⟩
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image _ w hne
  by_cases hb : m ∈ vertexBoundary (0 : Site d) L
  · exact ⟨m, hb, hmax⟩
  · refine absurd (hneg m hm hb) (not_lt.2 (Finset.sum_nonneg fun i _ => ?_))
    obtain ⟨h1, h2⟩ := unit_neighbours_mem_latticeCube hm hb i
    have := hmax _ h1
    have := hmax _ h2
    linarith

/-- **One-sided discrete maximum principle**: if `v` vanishes on the vertex boundary of
`{0, …, L}^d` and `Σ_i (2v(x) − v(x + e_i) − v(x − e_i)) ≤ K` off it, then `v ≤ K L²/8`. -/
theorem le_of_discreteLaplacian_le (hd : 1 ≤ d) (L : ℕ) (v : Site d → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hzero : ∀ x ∈ vertexBoundary (0 : Site d) L, v x = 0)
    (hlap : ∀ x ∈ latticeCube (0 : Site d) L, x ∉ vertexBoundary 0 L →
      ∑ i, (2 * v x - v (x + unit i) - v (x - unit i)) ≤ K) :
    ∀ x ∈ latticeCube (0 : Site d) L, v x ≤ K * (L : ℝ) ^ 2 / 8 := by
  intro x hx
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set M : ℝ := d * (L : ℝ) ^ 2 with hM
  have hM0 : 0 ≤ M := by positivity
  set ε : ℝ := δ / (M + 1) with hε
  have hε0 : 0 < ε := by positivity
  have hεM : ε * (M + 1) = δ := div_mul_cancel₀ _ (by positivity)
  set c : ℝ := K / (2 * d) + ε with hc
  have hc0 : 0 ≤ c := by positivity
  have hcd : c * (2 * d) = K + 2 * d * ε := by
    rw [hc]
    field_simp
  obtain ⟨y, hy, hymax⟩ := exists_boundary_max_of_discreteLaplacian_neg L
    (fun z => v z + c * cubeBarrier L z) (by
      intro z hz hzb
      rw [discreteLaplacian_add_smul, cubeBarrier_discreteLaplacian]
      have := hlap z hz hzb
      nlinarith [mul_pos hd0 hε0])
  have hyL : y ∈ latticeCube (0 : Site d) L := (Finset.mem_filter.1 hy).1
  have h1 := hymax x hx
  have h2 := cubeBarrier_le hyL
  rw [hzero y hy, zero_add] at h1
  have h3 := mul_le_mul_of_nonneg_left h2 hc0
  have h4 := mul_nonneg hc0 (cubeBarrier_nonneg L x)
  have h5 : c * (d * (L : ℝ) ^ 2 / 4) = K * (L : ℝ) ^ 2 / 8 + ε * M / 4 := by
    rw [hM]
    have : c = K / (2 * d) + ε := hc
    rw [this]
    field_simp
    ring
  have h6 : ε * M / 4 ≤ δ := by nlinarith
  linarith

/-- **The discrete maximum principle on a lattice cube**: if `v` vanishes on the vertex boundary of
`{0, …, L}^d` and `|Σ_i (2v(x) − v(x + e_i) − v(x − e_i))| ≤ K` at its other vertices, then
`|v| ≤ K L²/8` on the cube: `v ± K|x − x₀|²/(2d)`, `x₀` the centre, is discretely subharmonic (the
discrete Laplacian of `|x − x₀|²` is `2d`), so its maximum is on the vertex boundary, where it is
at most `K L²/8`. -/
theorem abs_le_of_abs_discreteLaplacian_le (hd : 1 ≤ d) (L : ℕ) (v : Site d → ℝ) (K : ℝ)
    (hK : 0 ≤ K)
    (hzero : ∀ x ∈ vertexBoundary (0 : Site d) L, v x = 0)
    (hlap : ∀ x ∈ latticeCube (0 : Site d) L, x ∉ vertexBoundary 0 L →
      |∑ i, (2 * v x - v (x + unit i) - v (x - unit i))| ≤ K) :
    ∀ x ∈ latticeCube (0 : Site d) L, |v x| ≤ K * (L : ℝ) ^ 2 / 8 := by
  intro x hx
  rw [abs_le]
  refine ⟨?_, le_of_discreteLaplacian_le hd L v K hK hzero
    (fun y hy hyb => (abs_le.1 (hlap y hy hyb)).2) x hx⟩
  have h := le_of_discreteLaplacian_le hd L (fun z => -v z) K hK
    (fun y hy => by simp [hzero y hy])
    (fun y hy hyb => by
      have h1 := (abs_le.1 (hlap y hy hyb)).1
      have h2 : ∑ i, (2 * -v y - -v (y + unit i) - -v (y - unit i)) =
          -∑ i, (2 * v y - v (y + unit i) - v (y - unit i)) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      linarith) x hx
  linarith

end LatticeHC

end
