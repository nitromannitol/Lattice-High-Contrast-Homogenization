import LatticeHC.Support.TwoScale.GapPointwise
import LatticeHC.Support.WeakNorm.OscField

/-!
# Tile weights, the strip, and the slope error

Step 3 of the proof of `e:general-dirichlet` and `e:general-bracket`: the face weights of the tile
edges add up to `d⌊L/r⌋^d r^d`, the strip weights `ρ_e = w_e − Σ_y w_y(e)` add up to at most `d² r
L^{d−1}`, and on the edges of every tile `|∇ū − ξ_y| ≤ d r S` when the second differences of `ū` in
the cube are at most `S` (telescoping from the corner of the tile).
-/

open LatticeProb

noncomputable section

namespace LatticeHC

/-- The number of tiles of `{0, …, L}^d` of side `r` is `⌊L/r⌋^d`. -/
theorem card_tileIndex (d L r : ℕ) : (tileIndex d L r).card = (L / r) ^ d := by
  simp [tileIndex, Fintype.card_piFinset]

/-- **Bernoulli-type bound**: for `0 ≤ K ≤ L`, `L^d − K^d ≤ d L^{d−1} (L − K)`. -/
theorem pow_sub_pow_le_mul_pow_pred_mul_sub {K L : ℝ} (hK : 0 ≤ K) (hKL : K ≤ L) (d : ℕ) :
    L ^ d - K ^ d ≤ d * L ^ (d - 1) * (L - K) := by
  have h := abs_pow_sub_pow_le (a := L) (b := K) (n := d)
  rw [abs_of_nonneg (sub_nonneg.2 hKL), abs_of_nonneg (hK.trans hKL), abs_of_nonneg hK,
    max_eq_left hKL] at h
  have h2 : L ^ d - K ^ d ≤ |L ^ d - K ^ d| := le_abs_self _
  nlinarith [h, h2]

variable {d : ℕ}

/-- The face weights of the edges of the tiles of `{0, …, L}^d` add up to `d ⌊L/r⌋^d r^d`. -/
theorem sum_tile_edgesOf_faceWeight_eq (L r : ℕ) (hr : 1 ≤ r) :
    ∑ y ∈ tileIndex d L r, ∑ e ∈ edgesOf (tileCorner r y) r, faceWeight (tileCorner r y) r e =
      d * ((L / r : ℕ) : ℝ) ^ d * (r : ℝ) ^ d := by
  rw [Finset.sum_congr rfl fun y _ => sum_edgesOf_faceWeight_eq (tileCorner r y) hr,
    Finset.sum_const, card_tileIndex, nsmul_eq_mul]
  push_cast
  ring

/-- **The strip defect**: the sum over the edges of the cube of `w_e − Σ_y [e ∈ tile y] w_y(e)` is
the total face weight of the cube minus that of the tiles. -/
theorem sum_strip_faceWeight_eq (L r : ℕ) (hr : 1 ≤ r) (hL : 1 ≤ L) :
    ∑ e ∈ edgesOf (0 : Site d) L, (faceWeight 0 L e - ∑ y ∈ tileIndex d L r,
          (if e ∈ edgesOf (tileCorner r y) r then faceWeight (tileCorner r y) r e else 0)) =
      d * (L : ℝ) ^ d - d * ((L / r : ℕ) : ℝ) ^ d * (r : ℝ) ^ d := by
  rw [Finset.sum_sub_distrib, sum_edgesOf_faceWeight_eq 0 hL,
    sum_edgesOf_sum_tile_ite L r (fun y e => faceWeight (tileCorner r y) r e),
    sum_tile_edgesOf_faceWeight_eq L r hr]

/-- **Tile weights and the strip** (Step 3 of the proof of `e:general-dirichlet` and
`e:general-bracket`): for `1 ≤ r ≤ L`, the face weights
of the edges of the tiles add up to `d ⌊L/r⌋^d r^d`, and `Σ_{e ⊂ cube} ρ_e ≤ d² r L^{d−1}` for
`ρ_e = w_e − Σ_y w_y(e)` (the total face weight of a cube of side `ℓ` is `d ℓ^d`, so
`Σ_e ρ_e = d(L^d − (r⌊L/r⌋)^d)` and `0 ≤ L − r⌊L/r⌋ < r`). -/
theorem tile_weights_and_strip (L r : ℕ) (hr : 1 ≤ r) (hrL : r ≤ L) :
    ∑ y ∈ tileIndex d L r, ∑ e ∈ edgesOf (tileCorner r y) r, faceWeight (tileCorner r y) r e =
        d * ((L / r : ℕ) : ℝ) ^ d * (r : ℝ) ^ d ∧
      ∑ e ∈ edgesOf (0 : Site d) L, (faceWeight 0 L e - ∑ y ∈ tileIndex d L r,
          (if e ∈ edgesOf (tileCorner r y) r then faceWeight (tileCorner r y) r e else 0)) ≤
        (d : ℝ) ^ 2 * r * (L : ℝ) ^ (d - 1) := by
  refine ⟨sum_tile_edgesOf_faceWeight_eq L r hr, ?_⟩
  rw [sum_strip_faceWeight_eq L r hr (hr.trans hrL)]
  have hK : (((L / r : ℕ) : ℝ) * r) ≤ L := by exact_mod_cast Nat.div_mul_le_self L r
  have hLK : (L : ℝ) - ((L / r : ℕ) : ℝ) * r ≤ r := by
    have h : L < (L / r + 1) * r := by
      have h1 := Nat.div_add_mod L r
      have h2 := Nat.mod_lt L (show 0 < r by omega)
      nlinarith
    have h' : (L : ℝ) < (((L / r : ℕ) : ℝ) + 1) * r := by exact_mod_cast h
    nlinarith
  have hbern := pow_sub_pow_le_mul_pow_pred_mul_sub (K := ((L / r : ℕ) : ℝ) * r) (L := (L : ℝ))
    (by positivity) hK d
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hLd : (0 : ℝ) ≤ (L : ℝ) ^ (d - 1) := by positivity
  calc (d : ℝ) * (L : ℝ) ^ d - d * ((L / r : ℕ) : ℝ) ^ d * (r : ℝ) ^ d
      = d * ((L : ℝ) ^ d - (((L / r : ℕ) : ℝ) * r) ^ d) := by rw [mul_pow]; ring
    _ ≤ d * (d * (L : ℝ) ^ (d - 1) * (L - ((L / r : ℕ) : ℝ) * r)) :=
        mul_le_mul_of_nonneg_left hbern hd0
    _ ≤ d * (d * (L : ℝ) ^ (d - 1) * r) := by gcongr
    _ = (d : ℝ) ^ 2 * r * (L : ℝ) ^ (d - 1) := by ring

/-- **Oscillation of a function with bounded unit steps inside a box**: if `x ∈ P + {0, …, L}^d`
and `|g(y + e_i) − g(y)| ≤ B` whenever `P ≤ y` and `y + e_i ≤ x` coordinatewise, then
`|g x − g P| ≤ d L B` (apply `abs_sub_le_of_mem_latticeCube` to `g` composed with the projection
onto the box `[P, x]`). -/
theorem abs_sub_le_of_box_step_bound {g : Site d → ℝ} {B : ℝ} (hB : 0 ≤ B) {P x : Site d}
    {L : ℕ} (hx : x ∈ latticeCube P L)
    (hg : ∀ (y : Site d) (i : Fin d), (∀ k, P k ≤ y k) → (∀ k, (y + unit i) k ≤ x k) →
      |g (y + unit i) - g y| ≤ B) :
    |g x - g P| ≤ d * L * B := by
  rw [mem_latticeCube_iff_coord] at hx
  set c : Site d → Site d := fun y k => max (P k) (min (y k) (x k)) with hc
  have hPx : ∀ k, P k ≤ x k := fun k => (hx k).1
  have hcx : c x = x := by
    funext k
    have := hPx k
    simp only [hc]
    omega
  have hcP : c P = P := by
    funext k
    have := hPx k
    simp only [hc]
    omega
  have hstep : ∀ (y : Site d) (i : Fin d), |g (c (y + unit i)) - g (c y)| ≤ B := by
    intro y i
    by_cases hlo : y i < P i
    · have : c (y + unit i) = c y := by
        funext k
        by_cases hk : k = i
        · subst hk
          have := hPx k
          simp only [hc, Pi.add_apply, unit, Pi.single_eq_same]
          omega
        · simp [hc, unit, hk]
      rw [this, sub_self, abs_zero]
      exact hB
    by_cases hhi : x i ≤ y i
    · have : c (y + unit i) = c y := by
        funext k
        by_cases hk : k = i
        · subst hk
          have := hPx k
          simp only [hc, Pi.add_apply, unit, Pi.single_eq_same]
          omega
        · simp [hc, unit, hk]
      rw [this, sub_self, abs_zero]
      exact hB
    · have hshift : c (y + unit i) = c y + unit i := by
        funext k
        by_cases hk : k = i
        · subst hk
          have := hPx k
          simp only [hc, Pi.add_apply, unit, Pi.single_eq_same]
          omega
        · simp [hc, unit, hk]
      rw [hshift]
      refine hg (c y) i (fun k => le_max_left _ _) fun k => ?_
      by_cases hk : k = i
      · subst hk
        have := hPx k
        simp only [hc, Pi.add_apply, unit, Pi.single_eq_same]
        omega
      · have := hPx k
        simp only [hc, Pi.add_apply, unit, Pi.single_eq_of_ne hk, add_zero]
        omega
  have h := abs_sub_le_of_mem_latticeCube (g := fun y => g (c y)) hB hstep
    (mem_latticeCube_iff_coord P x L |>.2 hx)
  simpa only [hcx, hcP] using h

/-- **The slope error on a tile**: if the second differences of `ū` at points
of `{0, …, L}^d` are at most `S`, then `|∇ū(e) − ξ_y| ≤ d r S` on the edges of every tile
(telescope `∇_j ū` from the corner of the tile to `e.src`, one coordinate step at a time). -/
theorem abs_grad_sub_tileSlope_le (L r : ℕ) (ū : Site d → ℝ) (S : ℝ) (hS0 : 0 ≤ S)
    (hS : ∀ (x : Site d) (i j : Fin d), x ∈ latticeCube (0 : Site d) L →
      x + unit i ∈ latticeCube (0 : Site d) L → x + unit j ∈ latticeCube (0 : Site d) L →
      x + unit i + unit j ∈ latticeCube (0 : Site d) L →
      |ū (x + unit i + unit j) - ū (x + unit i) - ū (x + unit j) + ū x| ≤ S)
    (y : Fin d → ℕ) (hy : y ∈ tileIndex d L r) (e : Edge d)
    (he : e ∈ edgesOf (tileCorner r y) r) :
    |(ū e.tgt - ū e.src) - tileSlope ū r y e.2| ≤ d * r * S := by
  obtain ⟨p, j⟩ := e
  simp only [edgesOf, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at he
  obtain ⟨hp, hpj⟩ := he
  have hsub := latticeCube_tile_subset hy
  have hp' := (mem_latticeCube_iff_coord _ _ _).1 hp
  have hpj' := (mem_latticeCube_iff_coord _ _ _).1 hpj
  have hunit : ∀ (k i : Fin d), (unit i : Site d) k = if k = i then 1 else 0 := by
    intro k i
    simp [unit, Pi.single_apply]
  have hu : ∀ i k, 0 ≤ (unit i : Site d) k := fun i k => by
    rw [hunit]; split_ifs <;> omega
  have hmem : ∀ q : Site d, (∀ k, tileCorner r y k ≤ q k) →
      (∀ k, q k ≤ p k + (unit j : Site d) k) → q ∈ latticeCube (0 : Site d) L := by
    intro q hq1 hq2
    refine hsub ((mem_latticeCube_iff_coord _ _ _).2 fun k => ⟨hq1 k, ?_⟩)
    exact (hq2 k).trans (hpj' k).2
  have h := abs_sub_le_of_box_step_bound (g := fun z => ū (z + unit j) - ū z) hS0 hp
    (fun z i hz hzi => by
      have hb : ∀ k, z k + (unit i : Site d) k ≤ p k := hzi
      have h1 := hS z i j
        (hmem z hz fun k => by have := hb k; have := hu i k; have := hu j k; omega)
        (hmem (z + unit i)
          (fun k => by have := hz k; have := hu i k; simp only [Pi.add_apply]; omega)
          (fun k => by have := hb k; have := hu j k; simp only [Pi.add_apply]; omega))
        (hmem (z + unit j)
          (fun k => by have := hz k; have := hu j k; simp only [Pi.add_apply]; omega)
          (fun k => by have := hb k; have := hu i k; simp only [Pi.add_apply]; omega))
        (hmem (z + unit i + unit j) (fun k => by
            have := hz k; have := hu i k; have := hu j k; simp only [Pi.add_apply]; omega)
          (fun k => by have := hb k; have := hu i k; simp only [Pi.add_apply]; omega))
      convert h1 using 2
      ring)
  simpa [Edge.tgt, Edge.src, tileSlope] using h

end LatticeHC

end
