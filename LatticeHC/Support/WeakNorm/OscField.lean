import LatticeHC.Support.AppendixA.DirichletHarmonic
import LatticeHC.Support.AppendixA.FaceWeight
import LatticeHC.Support.Lattice.Membership
import LatticeHC.Support.WeakNorm.BlockOscGrad
import LatticeHC.Support.WeakNorm.Multiscale
import LatticeHC.Support.WeakNorm.TorusCalculus

/-!
# The cutoff field near a constant field

For `F(e) = (φ(src e) − m)∇ψ(e)` on `Q = P +
{0, …, L}^d` with `|∇ψ| ≤ C₁/N` and `|∇²ψ| ≤ C₂/N²`, the face-weighted mean square distance of `F`
to the constant field `K_j = (φ̄ − m)∇_jψ(P)` is at most `2(C₁/N)² d L^{-d} Σ_{x∈Q} |φ(x) − φ̄|² +
2d|φ̄ − m|²(dLC₂/N²)²`, by telescoping `∇ψ` along coordinate paths from `P`.
-/

open LatticeProb

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- **A function with bounded unit steps is Lipschitz along coordinate paths**: if
`|g(y + e_i) − g(y)| ≤ B` for all `y`, `i`, and `x` lies coordinatewise above `P` with total
coordinate distance `n = Σ_i (x_i − P_i)`, then `|g x − g P| ≤ B n`. -/
theorem abs_sub_le_of_unit_step_bound {g : Site d → ℝ} {B : ℝ}
    (hg : ∀ (y : Site d) (i : Fin d), |g (y + unit i) - g y| ≤ B) (P : Site d) :
    ∀ (n : ℕ) (x : Site d), (∀ i, P i ≤ x i) → ∑ i, (x i - P i).toNat = n →
      |g x - g P| ≤ B * n := by
  intro n
  induction n with
  | zero =>
    intro x hx hsum
    have hxP : x = P := by
      funext i
      have h0 := (Finset.sum_eq_zero_iff.mp hsum) i (Finset.mem_univ i)
      have := hx i
      omega
    subst hxP
    simp
  | succ n ih =>
    intro x hx hsum
    have hex : ∃ i, P i < x i := by
      by_contra hcon
      have hle : ∀ i, x i ≤ P i := fun i => not_lt.mp fun h => hcon ⟨i, h⟩
      have h0 : ∑ i, (x i - P i).toNat = 0 :=
        Finset.sum_eq_zero fun i _ => by have := hle i; omega
      omega
    obtain ⟨i, hi⟩ := hex
    have hcoord : ∀ k, (x - unit i) k = x k - if k = i then 1 else 0 := by
      intro k
      by_cases hk : k = i
      · subst hk; simp [unit]
      · simp [unit, hk]
    have hx' : ∀ k, P k ≤ (x - unit i) k := by
      intro k
      have h1 := hx k
      rw [hcoord k]
      by_cases hk : k = i
      · subst hk; simp; omega
      · simp [hk]; exact h1
    have hsum' : ∑ k, ((x - unit i) k - P k).toNat = n := by
      have hk : ∀ k, ((x - unit i) k - P k).toNat + (if k = i then 1 else 0) =
          (x k - P k).toNat := by
        intro k
        rw [hcoord k]
        by_cases hki : k = i
        · subst hki; simp; omega
        · simp [hki]
      have h2 : ∑ k, (((x - unit i) k - P k).toNat + (if k = i then 1 else 0)) = n + 1 := by
        rw [← hsum]; exact Finset.sum_congr rfl fun k _ => hk k
      rw [Finset.sum_add_distrib] at h2
      simp at h2
      omega
    have hrec := ih (x - unit i) hx' hsum'
    have hstep := hg (x - unit i) i
    rw [sub_add_cancel] at hstep
    calc |g x - g P| = |(g x - g (x - unit i)) + (g (x - unit i) - g P)| := by ring_nf
      _ ≤ |g x - g (x - unit i)| + |g (x - unit i) - g P| := abs_add_le _ _
      _ ≤ B + B * n := add_le_add hstep hrec
      _ = B * ((n + 1 : ℕ) : ℝ) := by push_cast; ring

/-- **Oscillation of a function with bounded unit steps on a cube**: if `|g(y + e_i) − g(y)| ≤ B`
for all `y`, `i`, then `|g x − g P| ≤ d L B` for `x ∈ P + {0, …, L}^d`. -/
theorem abs_sub_le_of_mem_latticeCube {g : Site d → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ (y : Site d) (i : Fin d), |g (y + unit i) - g y| ≤ B) {P x : Site d} {L : ℕ}
    (hx : x ∈ latticeCube P L) : |g x - g P| ≤ d * L * B := by
  rw [mem_latticeCube_iff_coord] at hx
  have hpath := abs_sub_le_of_unit_step_bound hg P _ x (fun i => (hx i).1) rfl
  have hn : ∑ i, (x i - P i).toNat ≤ d * L := by
    calc ∑ i, (x i - P i).toNat ≤ ∑ _i : Fin d, L :=
          Finset.sum_le_sum fun i _ => by have := hx i; omega
      _ = d * L := by simp
  have hn' : ((∑ i, (x i - P i).toNat : ℕ) : ℝ) ≤ d * L := by exact_mod_cast hn
  calc |g x - g P| ≤ B * ((∑ i, (x i - P i).toNat : ℕ) : ℝ) := hpath
    _ ≤ B * (d * L) := mul_le_mul_of_nonneg_left hn' hB
    _ = d * L * B := by ring

/-- **The face weights of the edges of a cube sum to `d L^d`** for `L ≥ 1`. -/
theorem sum_edgesOf_faceWeight_eq (z : Site d) {L : ℕ} (hL : 1 ≤ L) :
    ∑ e ∈ edgesOf z L, faceWeight z L e = d * (L : ℝ) ^ d := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun e : Edge d => e.2) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  simp [sum_faceWeight_eq z hL]

/-- **Power mean over the edges of a cube**: for `f ≥ 0`, `L ≥ 1` and `n ≥ 1`, the face weights
`w_□(e)` have total mass `d L^d`, so Jensen for the weights `w_e / (d L^d)` gives
`(L^{−d} Σ_e w_e f_e)^n ≤ d^{n−1} L^{−d} Σ_e w_e f_e^n`. -/
theorem cubeMean_pow_le (f : Edge d → ℝ) (hf : ∀ e, 0 ≤ f e) (z : Site d) {L : ℕ}
    (hL : 1 ≤ L) {n : ℕ} (hn : 1 ≤ n) :
    (((L : ℝ) ^ d)⁻¹ * ∑ e ∈ edgesOf z L, faceWeight z L e * f e) ^ n ≤
      (d : ℝ) ^ (n - 1) *
        (((L : ℝ) ^ d)⁻¹ * ∑ e ∈ edgesOf z L, faceWeight z L e * f e ^ n) := by
  have hW : ∑ e ∈ edgesOf z L, faceWeight z L e = d * (L : ℝ) ^ d := sum_edgesOf_faceWeight_eq z hL
  have hLpos : (0 : ℝ) < (L : ℝ) ^ d := by
    have : (0 : ℝ) < L := by exact_mod_cast hL
    positivity
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h0 : ∀ e ∈ edgesOf z L, faceWeight z L e = 0 := by
      rw [← Finset.sum_eq_zero_iff_of_nonneg fun e _ => faceWeight_nonneg z L e, hW]
      simp
    have hs1 : ∑ e ∈ edgesOf z L, faceWeight z L e * f e = 0 :=
      Finset.sum_eq_zero fun e he => by rw [h0 e he, zero_mul]
    have hs2 : ∑ e ∈ edgesOf z L, faceWeight z L e * f e ^ n = 0 :=
      Finset.sum_eq_zero fun e he => by rw [h0 e he, zero_mul]
    rw [hs1, hs2]
    simp [zero_pow (Nat.pos_iff_ne_zero.1 hn)]
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hWpos : 0 < (d : ℝ) * (L : ℝ) ^ d := by positivity
  have hjensen := Real.pow_arith_mean_le_arith_mean_pow (edgesOf z L)
    (fun e => faceWeight z L e / (d * (L : ℝ) ^ d)) f
    (fun e _ => div_nonneg (faceWeight_nonneg z L e) hWpos.le)
    (by rw [← Finset.sum_div, hW, div_self hWpos.ne']) (fun e _ => hf e) n
  have e1 : ∑ e ∈ edgesOf z L, faceWeight z L e / (d * (L : ℝ) ^ d) * f e =
      (∑ e ∈ edgesOf z L, faceWeight z L e * f e) / (d * (L : ℝ) ^ d) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun e _ => by ring
  have e2 : ∑ e ∈ edgesOf z L, faceWeight z L e / (d * (L : ℝ) ^ d) * f e ^ n =
      (∑ e ∈ edgesOf z L, faceWeight z L e * f e ^ n) / (d * (L : ℝ) ^ d) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun e _ => by ring
  rw [e1, e2] at hjensen
  have e3 : ((L : ℝ) ^ d)⁻¹ * ∑ e ∈ edgesOf z L, faceWeight z L e * f e =
      d * ((∑ e ∈ edgesOf z L, faceWeight z L e * f e) / (d * (L : ℝ) ^ d)) := by
    field_simp
  have e4 : (d : ℝ) ^ n = (d : ℝ) ^ (n - 1) * d := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  rw [e3, mul_pow]
  calc (d : ℝ) ^ n * ((∑ e ∈ edgesOf z L, faceWeight z L e * f e) / (d * (L : ℝ) ^ d)) ^ n
      ≤ (d : ℝ) ^ n * ((∑ e ∈ edgesOf z L, faceWeight z L e * f e ^ n) /
          (d * (L : ℝ) ^ d)) := mul_le_mul_of_nonneg_left hjensen (by positivity)
    _ = _ := by rw [e4]; field_simp

/-- **Face-weighted sums of a nonnegative function of the initial point of the edges** are bounded
by `d` times the sum over the sites of the cube. -/
theorem sum_edgesOf_faceWeight_mul_src_le (z : Site d) (L : ℕ) (f : Site d → ℝ)
    (hf : ∀ x, 0 ≤ f x) :
    ∑ e ∈ edgesOf z L, faceWeight z L e * f (Edge.src e) ≤ d * ∑ x ∈ latticeCube z L, f x := by
  calc ∑ e ∈ edgesOf z L, faceWeight z L e * f (Edge.src e) ≤
      ∑ e ∈ edgesOf z L, f (Edge.src e) :=
        Finset.sum_le_sum fun e _ =>
          mul_le_of_le_one_left (hf (Edge.src e)) (faceWeight_le_one z L e)
    _ ≤ ∑ e ∈ latticeCube z L ×ˢ (Finset.univ : Finset (Fin d)), f (Edge.src e) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun e he => (Finset.mem_filter.mp he).1) fun e _ _ => hf (Edge.src e)
    _ = d * ∑ x ∈ latticeCube z L, f x := by
        rw [Finset.sum_product]
        simp [Edge.src, Finset.mul_sum]

/-- **Pointwise bound for the cutoff field minus the constant field** at an edge `e` of the cube
`P + {0, …, L}^d`: `(F(e) − K_{j(e)})² ≤ 2(C₁/N)²(φ(src e) − φ̄)² + 2(φ̄ − m)²(dLC₂/N²)²`. -/
theorem cutoffField_sub_sq_le (P : Site d) (L N : ℕ) (φ ψ : Site d → ℝ)
    (m φbar C₁ C₂ : ℝ) (hψ1 : ∀ x (i : Fin d), |ψ (x + unit i) - ψ x| ≤ C₁ / N)
    (hψ2 : ∀ x (i j : Fin d), |secondDiff ψ i j x| ≤ C₂ / (N : ℝ) ^ 2)
    (hC₂ : 0 ≤ C₂ / (N : ℝ) ^ 2) {e : Edge d} (he : e ∈ edgesOf P L) :
    ((φ e.src - m) * (ψ e.tgt - ψ e.src) - (φbar - m) * (ψ (P + unit e.2) - ψ P)) ^ 2 ≤
      2 * (C₁ / N) ^ 2 * (φ e.src - φbar) ^ 2 +
        2 * ((φbar - m) ^ 2 * (d * L * C₂ / (N : ℝ) ^ 2) ^ 2) := by
  have hx : e.1 ∈ latticeCube P L :=
    (Finset.mem_product.mp (Finset.mem_filter.mp he).1).1
  have hg : ∀ (y : Site d) (i : Fin d),
      |(ψ (y + unit i + unit e.2) - ψ (y + unit i)) - (ψ (y + unit e.2) - ψ y)| ≤
        C₂ / (N : ℝ) ^ 2 := by
    intro y i
    have h := hψ2 y i e.2
    unfold secondDiff at h
    convert h using 2
    ring
  have hgx := abs_sub_le_of_mem_latticeCube (g := fun y => ψ (y + unit e.2) - ψ y) hC₂ hg hx
  have hs : (ψ e.tgt - ψ e.src) ^ 2 ≤ (C₁ / N) ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (hψ1 e.1 e.2) 2
    rwa [sq_abs] at h
  have ht : ((ψ (e.1 + unit e.2) - ψ e.1) - (ψ (P + unit e.2) - ψ P)) ^ 2 ≤
      (d * L * (C₂ / (N : ℝ) ^ 2)) ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hgx 2
    rwa [sq_abs] at h
  have hdecomp : (φ e.src - m) * (ψ e.tgt - ψ e.src) -
        (φbar - m) * (ψ (P + unit e.2) - ψ P) =
      (φ e.src - φbar) * (ψ e.tgt - ψ e.src) +
        (φbar - m) * ((ψ (e.1 + unit e.2) - ψ e.1) - (ψ (P + unit e.2) - ψ P)) := by
    simp only [Edge.src, Edge.tgt]
    ring
  rw [hdecomp]
  generalize (ψ e.tgt - ψ e.src) = s at hs ⊢
  generalize ((ψ (e.1 + unit e.2) - ψ e.1) - (ψ (P + unit e.2) - ψ P)) = t at ht ⊢
  have h1 : ((φ e.src - φbar) * s + (φbar - m) * t) ^ 2 ≤
      2 * ((φ e.src - φbar) * s) ^ 2 + 2 * ((φbar - m) * t) ^ 2 := by
    nlinarith [sq_nonneg ((φ e.src - φbar) * s - (φbar - m) * t)]
  have h2 : ((φ e.src - φbar) * s) ^ 2 ≤ (φ e.src - φbar) ^ 2 * (C₁ / N) ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left hs (sq_nonneg _)
  have h3 : ((φbar - m) * t) ^ 2 ≤ (φbar - m) ^ 2 * (d * L * (C₂ / (N : ℝ) ^ 2)) ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left ht (sq_nonneg _)
  have h4 : (d * L * (C₂ / (N : ℝ) ^ 2) : ℝ) = d * L * C₂ / (N : ℝ) ^ 2 := by ring
  rw [h4] at h3
  nlinarith [h1, h2, h3]

/-- **The cutoff field is close to a constant field on a cube**: for
`F(e) = (φ(src e) − m)∇ψ(e)` on `Q = P + {0, …, L}^d`, with
`|∇ψ| ≤ C₁/N` and `|∇²ψ| ≤ C₂/N²`, the distance of `F` to the constant field
`K_j = (φ̄ − m)∇_jψ(P)` satisfies
`cubeAvg_Q |F − K|² ≤ 2(C₁/N)² d L^{-d} Σ_{x∈Q} |φ(x) − φ̄|² + 2d|φ̄ − m|²(dLC₂/N²)²`
(write `F − K = (φ(src) − φ̄)∇ψ + (φ̄ − m)(∇ψ − ∇ψ(P))` and telescope `∇ψ` along the coordinate
directions from `P`). -/
theorem cubeAvg_sq_cutoffField_sub_le (P : Site d) (L N : ℕ) (φ ψ : Site d → ℝ)
    (m φbar C₁ C₂ : ℝ)
    (hψ1 : ∀ x (i : Fin d), |ψ (x + unit i) - ψ x| ≤ C₁ / N)
    (hψ2 : ∀ x (i j : Fin d), |secondDiff ψ i j x| ≤ C₂ / (N : ℝ) ^ 2) :
    cubeAvg P L (fun e => ((φ e.src - m) * (ψ e.tgt - ψ e.src) -
        (φbar - m) * (ψ (P + unit e.2) - ψ P)) ^ 2) ≤
      2 * (C₁ / N) ^ 2 * (d * ((L : ℝ) ^ d)⁻¹ * ∑ x ∈ latticeCube P L, (φ x - φbar) ^ 2) +
        2 * d * (φbar - m) ^ 2 * (d * L * C₂ / (N : ℝ) ^ 2) ^ 2 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hE : edgesOf P L = ∅ :=
      Finset.eq_empty_of_forall_notMem fun e _ => e.2.elim0
    simp [cubeAvg, hE]
  have hC₂ : 0 ≤ C₂ / (N : ℝ) ^ 2 := (abs_nonneg _).trans (hψ2 0 ⟨0, hd⟩ ⟨0, hd⟩)
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp [cubeAvg, zero_pow hd.ne']
  have hLd : (0 : ℝ) < (L : ℝ) ^ d := by positivity
  set A : ℝ := (C₁ / N) ^ 2 with hA
  set Bq : ℝ := (φbar - m) ^ 2 * (d * L * C₂ / (N : ℝ) ^ 2) ^ 2 with hBq
  have hA0 : 0 ≤ A := sq_nonneg _
  have hBq0 : 0 ≤ Bq := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hS := sum_edgesOf_faceWeight_mul_src_le P L (fun x => (φ x - φbar) ^ 2)
    fun x => sq_nonneg _
  have hW := sum_edgesOf_faceWeight_eq P hL
  unfold cubeAvg
  calc ((L : ℝ) ^ d)⁻¹ * ∑ e ∈ edgesOf P L, faceWeight P L e *
        ((φ e.src - m) * (ψ e.tgt - ψ e.src) - (φbar - m) * (ψ (P + unit e.2) - ψ P)) ^ 2
      ≤ ((L : ℝ) ^ d)⁻¹ * ∑ e ∈ edgesOf P L, faceWeight P L e *
        (2 * A * (φ e.src - φbar) ^ 2 + 2 * Bq) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e he => ?_) (inv_nonneg.mpr hLd.le)
        exact mul_le_mul_of_nonneg_left
          (cutoffField_sub_sq_le P L N φ ψ m φbar C₁ C₂ hψ1 hψ2 hC₂ he) (faceWeight_nonneg P L e)
    _ = ((L : ℝ) ^ d)⁻¹ * (2 * A * ∑ e ∈ edgesOf P L, faceWeight P L e * (φ e.src - φbar) ^ 2 +
        2 * Bq * ∑ e ∈ edgesOf P L, faceWeight P L e) := by
        congr 1
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ => ?_
        ring
    _ ≤ ((L : ℝ) ^ d)⁻¹ * (2 * A * (d * ∑ x ∈ latticeCube P L, (φ x - φbar) ^ 2) +
        2 * Bq * (d * (L : ℝ) ^ d)) := by
        rw [hW]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hLd.le)
        have := mul_le_mul_of_nonneg_left hS (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hA0)
        linarith
    _ = 2 * A * (d * ((L : ℝ) ^ d)⁻¹ * ∑ x ∈ latticeCube P L, (φ x - φbar) ^ 2) +
        2 * d * Bq := by
        field_simp
    _ = _ := by rw [hBq]; ring

end LatticeHC

end
