import LatticeHC.Support.AppendixA.OptimizerPair
import LatticeHC.Support.WeakNorm.CutoffSubdivision

/-!
# The pointwise cutoff-energy lower bound

For the optimizer difference `φ = u_N
− u_D` on a subdivided cube and a cutoff within `η` of `ψ_y ∈ [0, C_ψ]` on each child, the cutoff-
weighted energy of `φ` is at least `avg_y ψ_y 2J_y − 2ηJ_□ − 2C_ψ (avg_y 2J_y)^{1/2} (2(avg_y J_y −
J_□))^{1/2}`. The right side involves only the values `J(Q,p,q)`, so its expectation is controlled
by the means of `A_Q` and `B_Q`.
-/

open LatticeProb Matrix

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- **Cauchy–Schwarz for the bilinear energy**: `|ℰ_□(u, v)| ≤ ℰ_□(u)^{1/2} ℰ_□(v)^{1/2}` when the
conductances on the edges of the cube are positive. -/
theorem abs_cubeBilin_le_sqrt_mul_sqrt (c : Edge d → ℝ) (z : Site d) (L : ℕ)
    (hc : ∀ e ∈ edgesOf z L, 0 < c e) (u v : Site d → ℝ) :
    |cubeBilin c z L u v| ≤ Real.sqrt (cubeEnergy c z L u) * Real.sqrt (cubeEnergy c z L v) := by
  have hu := cubeEnergy_nonneg c z L hc u
  rw [← Real.sqrt_mul hu]
  refine Real.abs_le_sqrt ?_
  set K : ℝ := ((L : ℝ) ^ d)⁻¹ with hK
  have hK0 : 0 ≤ K := by positivity
  have hw : ∀ e ∈ edgesOf z L, 0 ≤ faceWeight z L e * c e := fun e he =>
    mul_nonneg (faceWeight_nonneg z L e) (hc e he).le
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (edgesOf z L)
    (fun e => Real.sqrt (faceWeight z L e * c e) * (u e.tgt - u e.src))
    (fun e => Real.sqrt (faceWeight z L e * c e) * (v e.tgt - v e.src))
  have h1 : ∀ e ∈ edgesOf z L,
      Real.sqrt (faceWeight z L e * c e) * (u e.tgt - u e.src) *
          (Real.sqrt (faceWeight z L e * c e) * (v e.tgt - v e.src)) =
        faceWeight z L e * c e * ((u e.tgt - u e.src) * (v e.tgt - v e.src)) := fun e he => by
    rw [show Real.sqrt (faceWeight z L e * c e) * (u e.tgt - u e.src) *
        (Real.sqrt (faceWeight z L e * c e) * (v e.tgt - v e.src)) =
      (Real.sqrt (faceWeight z L e * c e) * Real.sqrt (faceWeight z L e * c e)) *
        ((u e.tgt - u e.src) * (v e.tgt - v e.src)) by ring,
      Real.mul_self_sqrt (hw e he)]
  have h2 : ∀ (w : Site d → ℝ), ∀ e ∈ edgesOf z L,
      (Real.sqrt (faceWeight z L e * c e) * (w e.tgt - w e.src)) ^ 2 =
        faceWeight z L e * c e * (w e.tgt - w e.src) ^ 2 := fun w e he => by
    rw [mul_pow, Real.sq_sqrt (hw e he)]
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl (h2 u), Finset.sum_congr rfl (h2 v)] at hcs
  unfold cubeBilin cubeEnergy
  rw [← hK]
  calc (K * ∑ e ∈ edgesOf z L, faceWeight z L e * c e *
          ((u e.tgt - u e.src) * (v e.tgt - v e.src))) ^ 2
      = K ^ 2 * (∑ e ∈ edgesOf z L, faceWeight z L e * c e *
          ((u e.tgt - u e.src) * (v e.tgt - v e.src))) ^ 2 := by ring
    _ ≤ K ^ 2 * ((∑ e ∈ edgesOf z L, faceWeight z L e * c e * (u e.tgt - u e.src) ^ 2) *
          ∑ e ∈ edgesOf z L, faceWeight z L e * c e * (v e.tgt - v e.src) ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg K)
    _ = _ := by ring

/-- **A lower bound for the energy of `v` in terms of `u` and `u - v`**:
`ℰ_□(v) ≥ ℰ_□(u) - 2 ℰ_□(u)^{1/2} ℰ_□(u - v)^{1/2}`. -/
theorem cubeEnergy_ge_sub_two_sqrt_mul_sqrt (c : Edge d → ℝ) (z : Site d) (L : ℕ)
    (hc : ∀ e ∈ edgesOf z L, 0 < c e) (u v : Site d → ℝ) :
    cubeEnergy c z L u -
        2 * (Real.sqrt (cubeEnergy c z L u) * Real.sqrt (cubeEnergy c z L (fun x => u x - v x))) ≤
      cubeEnergy c z L v := by
  have h := cubeEnergy_sub_eq c z L u (fun x => u x - v x)
  have hv : (fun x => u x - (fun x => u x - v x) x) = v := by
    funext x
    ring
  rw [hv] at h
  have hcs := abs_cubeBilin_le_sqrt_mul_sqrt c z L hc u (fun x => u x - v x)
  have hnn := cubeEnergy_nonneg c z L hc (fun x => u x - v x)
  have := (abs_le.1 hcs).2
  linarith

/-- **The weighted average of pointwise lower bounds**: if `E_y ≥ a_y - 2 a_y^{1/2} b_y^{1/2}`
for nonnegative `a_y, b_y` and the weights `ψ_y` lie in `[0, C_ψ]`, then
`avg ψ a - 2 C_ψ (avg a)^{1/2} (avg b)^{1/2} ≤ avg ψ E`, where `avg` is `n` times the sum. -/
theorem weighted_avg_ge_of_pointwise {ι : Type*} (P : Finset ι) (n : ℝ) (hn : 0 ≤ n)
    (a b E w : ι → ℝ) (Cψ : ℝ) (ha : ∀ y, 0 ≤ a y) (hb : ∀ y, 0 ≤ b y)
    (hw : ∀ y, 0 ≤ w y ∧ w y ≤ Cψ) (hC : 0 ≤ Cψ) (hE : ∀ y, a y - 2 * (√(a y) * √(b y)) ≤ E y) :
    n * ∑ y ∈ P, w y * a y - 2 * Cψ * √(n * ∑ y ∈ P, a y) * √(n * ∑ y ∈ P, b y) ≤
      n * ∑ y ∈ P, w y * E y := by
  have hCS : n * ∑ y ∈ P, √(a y) * √(b y) ≤ √(n * ∑ y ∈ P, a y) * √(n * ∑ y ∈ P, b y) := by
    have h := Real.sum_sqrt_mul_sqrt_le P ha hb
    have hsa : 0 ≤ ∑ y ∈ P, a y := Finset.sum_nonneg fun y _ => ha y
    have hsb : 0 ≤ ∑ y ∈ P, b y := Finset.sum_nonneg fun y _ => hb y
    rw [Real.sqrt_mul hn, Real.sqrt_mul hn,
      show √n * √(∑ y ∈ P, a y) * (√n * √(∑ y ∈ P, b y)) =
        (√n * √n) * (√(∑ y ∈ P, a y) * √(∑ y ∈ P, b y)) by ring, Real.mul_self_sqrt hn]
    exact mul_le_mul_of_nonneg_left h hn
  have hpt : ∀ y ∈ P, w y * a y - 2 * Cψ * (√(a y) * √(b y)) ≤ w y * E y := fun y _ => by
    have h1 : 0 ≤ √(a y) * √(b y) := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have h2 := mul_le_mul_of_nonneg_left (hE y) (hw y).1
    have h3 := mul_le_mul_of_nonneg_right (hw y).2 h1
    nlinarith
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  have h4 := mul_le_mul_of_nonneg_left hsum hn
  nlinarith

/-- **The pointwise cutoff-energy lower bound**: subdivide
`□ = {0, …, mN}^d` into its children; with `φ = u_N − u_D` the optimizer difference on `□`, `φ_y`
on child `y`, and a cutoff within `η` of `ψ_y ∈ [0, C_ψ]` on child `y`, the cutoff-weighted energy
of `φ` is at least `avg_y ψ_y 2J_y − 2η J_□ − 2C_ψ (avg_y 2J_y)^{1/2} (2(avg_y J_y − J_□))^{1/2}`
(the `J` identity, `ℰ_y(φ) ≥ ℰ_y(φ_y) − 2(ℰ_y(φ_y) ℰ_y(φ_y − φ))^{1/2}`, Cauchy–Schwarz, and the
additivity identity `avg_y ℰ_y(φ_y − φ) = 2(avg_y J_y − J_□)`). -/
theorem cutoff_energy_ge (c : Edge d → ℝ) (hc : ∀ e, 0 < c e) (m N : ℕ) (hm : 1 ≤ m)
    (hN : 1 ≤ N) (p q : Fin d → ℝ) (uN uD : Site d → ℝ)
    (huv : IsOptimizerPair c 0 (m * N) (fun e _ => hc e) p q uN uD)
    (uNc uDc : (Fin d → ℕ) → Site d → ℝ)
    (huvc : ∀ y, IsOptimizerPair c (fun i => (m : ℤ) * (y i : ℤ)) m (fun e _ => hc e) p q
      (uNc y) (uDc y))
    (ψ : Site d → ℝ) (ψc : (Fin d → ℕ) → ℝ) (η Cψ : ℝ)
    (hψ : ∀ y ∈ Fintype.piFinset (fun _ : Fin d => Finset.range N),
      ∀ x ∈ latticeCube (fun i => (m : ℤ) * (y i : ℤ)) m, |ψ x - ψc y| ≤ η)
    (hψc : ∀ y, 0 ≤ ψc y ∧ ψc y ≤ Cψ) :
    ((N : ℝ) ^ d)⁻¹ * ∑ y ∈ Fintype.piFinset (fun _ : Fin d => Finset.range N),
          ψc y * (2 * jValue c (fun i => (m : ℤ) * (y i : ℤ)) m (fun e _ => hc e) p q) -
        η * (2 * jValue c 0 (m * N) (fun e _ => hc e) p q) -
        2 * Cψ * Real.sqrt (((N : ℝ) ^ d)⁻¹ *
            ∑ y ∈ Fintype.piFinset (fun _ : Fin d => Finset.range N),
              2 * jValue c (fun i => (m : ℤ) * (y i : ℤ)) m (fun e _ => hc e) p q) *
          Real.sqrt (2 * (((N : ℝ) ^ d)⁻¹ *
            ∑ y ∈ Fintype.piFinset (fun _ : Fin d => Finset.range N),
              jValue c (fun i => (m : ℤ) * (y i : ℤ)) m (fun e _ => hc e) p q -
            jValue c 0 (m * N) (fun e _ => hc e) p q)) ≤
      (((m * N : ℕ) : ℝ) ^ d)⁻¹ * ∑ e ∈ edgesOf 0 (m * N),
        faceWeight 0 (m * N) e * ψ e.tgt * c e *
          ((uN e.tgt - uD e.tgt) - (uN e.src - uD e.src)) ^ 2 := by
  classical
  have hm0 : 1 ≤ m * N := Nat.mul_pos hm hN
  have hCψ : 0 ≤ Cψ := (hψc 0).1.trans (hψc 0).2
  -- (a) E1 with `u = φ = u_N - u_D`.
  have hE1 := abs_cutoff_energy_sub_avg_le c hc 0 m N hm hN (fun x => uN x - uD x) ψ ψc η
    (fun y hy x hx => hψ y hy x (by simpa only [zero_add] using hx))
  simp only [zero_add] at hE1
  have hE1' := (abs_le.1 hE1).1
  have hEφ := huv.cubeEnergy_eq hm0
  -- (b), (c): pointwise bound and averaging.
  have hmain := weighted_avg_ge_of_pointwise (Fintype.piFinset fun _ : Fin d => Finset.range N)
    ((N : ℝ) ^ d)⁻¹ (by positivity)
    (fun y => cubeEnergy c (fun i => (m : ℤ) * (y i : ℤ)) m (fun x => uNc y x - uDc y x))
    (fun y => cubeEnergy c (fun i => (m : ℤ) * (y i : ℤ)) m
      (fun x => (uNc y x - uDc y x) - (uN x - uD x)))
    (fun y => cubeEnergy c (fun i => (m : ℤ) * (y i : ℤ)) m (fun x => uN x - uD x))
    ψc Cψ (fun y => cubeEnergy_nonneg c _ m (fun e _ => hc e) _)
    (fun y => cubeEnergy_nonneg c _ m (fun e _ => hc e) _) hψc hCψ
    (fun y => cubeEnergy_ge_sub_two_sqrt_mul_sqrt c _ m (fun e _ => hc e) _ _)
  have ha : ∀ y, cubeEnergy c (fun i => (m : ℤ) * (y i : ℤ)) m (fun x => uNc y x - uDc y x) =
      2 * jValue c (fun i => (m : ℤ) * (y i : ℤ)) m (fun e _ => hc e) p q := fun y =>
    (huvc y).cubeEnergy_eq hm
  simp only [ha] at hmain
  -- (d): additivity.
  have hadd := avg_jFunctional_sub_eq c 0 m N hm hN p q (fun x => uN x - uD x)
    (fun y x => uNc y x - uDc y x) (huv.condLaplacian_eq_zero hm0)
    (fun y x hx hxb => by
      simp only [zero_add] at hx hxb
      exact (huvc y).condLaplacian_eq_zero hm x hx hxb)
    (fun y v hv => by
      simp only [zero_add] at hv ⊢
      exact (huvc y).critical v hv)
  simp only [zero_add] at hadd
  have hJ : ∀ y, jFunctional c (fun i => (m : ℤ) * (y i : ℤ)) m p q
      (fun x => uNc y x - uDc y x) =
      jValue c (fun i => (m : ℤ) * (y i : ℤ)) m (fun e _ => hc e) p q := fun y =>
    (huvc y).jFunctional_eq hm
  simp only [hJ, huv.jFunctional_eq hm0, ← Finset.sum_div] at hadd
  have hb : ((N : ℝ) ^ d)⁻¹ * ∑ y ∈ Fintype.piFinset (fun _ : Fin d => Finset.range N),
        cubeEnergy c (fun i => (m : ℤ) * (y i : ℤ)) m
          (fun x => (uNc y x - uDc y x) - (uN x - uD x)) =
      2 * (((N : ℝ) ^ d)⁻¹ * ∑ y ∈ Fintype.piFinset (fun _ : Fin d => Finset.range N),
        jValue c (fun i => (m : ℤ) * (y i : ℤ)) m (fun e _ => hc e) p q -
        jValue c 0 (m * N) (fun e _ => hc e) p q) := by
    linarith
  rw [hb] at hmain
  rw [hEφ] at hE1'
  linarith

end LatticeHC

end
