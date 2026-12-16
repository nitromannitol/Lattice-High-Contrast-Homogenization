import LatticeHC.Model.CoarseMoments
import LatticeHC.Support.AppendixA.BlockAverageVariance
import LatticeHC.Support.AppendixA.CoarseEntryIntegrable
import LatticeHC.Support.AppendixA.OptimizerPair
import LatticeHC.Support.WeakNorm.JValueMean

/-!
# The mean of the linear lower bound of the cutoff energy

After `2C_ψ√U√V ≤ tU + C_ψ²V/t`, the lower bound of the cutoff-weighted energy is linear in the `J`
values; with `|p| = 1`, `q = b_n^{-1}p` and `t = 2^{-d}/4` its mean is at least `2^{-d}/4·δ_n −
K((a_k − a_n) + (b_k − b_n)/b_n²)` with `K = 2^{-d}/4 + 4·2^d C_ψ²`, by the stationary means of the
`J` values.
-/

open LatticeProb Matrix MeasureTheory Finset

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- The linear lower bound of the cutoff-weighted energy in the `J` values:
`avg_y (ψ_y − t) 2J_y − η 2J_□ − (C_ψ²/t) 2(avg_y J_y − J_□)` for the children
`m y + {0, …, m}^d`, `y ∈ {0, …, N − 1}^d`, of `□ = {0, …, mN}^d` (the right side of
`cutoff_energy_ge` after `2C_ψ √U √V ≤ tU + C_ψ² V/t`). -/
def cutoffLowerLinear (c : Edge d → ℝ) (hc : ∀ e, 0 < c e) (m N : ℕ) (p q : Fin d → ℝ)
    (ψc : (Fin d → ℕ) → ℝ) (η t Cψ : ℝ) : ℝ :=
  ((N : ℝ) ^ d)⁻¹ * ∑ y ∈ Fintype.piFinset (fun _ : Fin d => range N),
      (ψc y - t) * (2 * jValue c (fun i => (m : ℤ) * (y i : ℤ)) m (fun e _ => hc e) p q) -
    η * (2 * jValue c 0 (m * N) (fun e _ => hc e) p q) -
    Cψ ^ 2 / t * (2 * (((N : ℝ) ^ d)⁻¹ * ∑ y ∈ Fintype.piFinset (fun _ : Fin d => range N),
        jValue c (fun i => (m : ℤ) * (y i : ℤ)) m (fun e _ => hc e) p q -
      jValue c 0 (m * N) (fun e _ => hc e) p q))

/-- The real-number inequality closing the argument: with `s ≥ g − η`, `η ≤ g/4`, `t = g/4`,
`D, Δ ≥ 0` and `g = 2^{-d}`, the mean `(s − t)(D + Δ) − η D − (C_ψ²/t) Δ` of the linear lower
bound is at least `(g/4) D − (g/4 + 4·2^d C_ψ²) Δ`. -/
theorem cutoff_lower_mean_bound_le_of_le_half_pow (s η D Δ Cψ : ℝ) (hη : η ≤ (1 / 2 : ℝ) ^ d / 4)
    (hs : (1 / 2 : ℝ) ^ d - η ≤ s) (hD : 0 ≤ D) (hΔ : 0 ≤ Δ) :
    (1 / 2 : ℝ) ^ d / 4 * D - ((1 / 2 : ℝ) ^ d / 4 + 4 * 2 ^ d * Cψ ^ 2) * Δ ≤
      (s - (1 / 2 : ℝ) ^ d / 4) * (D + Δ) - η * D -
        Cψ ^ 2 / ((1 / 2 : ℝ) ^ d / 4) * Δ := by
  have hgh : (1 / 2 : ℝ) ^ d * 2 ^ d = 1 := by
    rw [← mul_pow]
    norm_num
  have hg : (0 : ℝ) < (1 / 2 : ℝ) ^ d := by positivity
  generalize (2 : ℝ) ^ d = h at hgh ⊢
  generalize (1 / 2 : ℝ) ^ d = g at hgh hg hη hs ⊢
  have hw : Cψ ^ 2 / (g / 4) = 4 * h * Cψ ^ 2 := by
    rw [div_eq_iff (by positivity)]
    have : 4 * h * Cψ ^ 2 * (g / 4) = (g * h) * Cψ ^ 2 := by ring
    rw [this, hgh, one_mul]
  rw [hw]
  have h1 : 0 ≤ s - 2 * (g / 4) - η := by linarith
  have h2 : 0 ≤ s := by linarith
  nlinarith [mul_nonneg h1 hD, mul_nonneg h2 hΔ]

/-- Integrability and mean of a finite linear combination of integrable functions with
constant means, in the shape of `cutoffLowerLinear`. -/
theorem integrable_and_integral_cutoff_linear_combination {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (S : Finset ι) (J : ι → Ω → ℝ) (K : Ω → ℝ)
    (u v r η t w : ℝ) (ψ : ι → ℝ) (hJ : ∀ y ∈ S, Integrable (J y) μ) (hK : Integrable K μ)
    (hJm : ∀ y ∈ S, ∫ ω, J y ω ∂μ = u) (hKm : ∫ ω, K ω ∂μ = v) :
    Integrable (fun ω => r * ∑ y ∈ S, (ψ y - t) * (2 * J y ω) - η * (2 * K ω) -
        w * (2 * (r * ∑ y ∈ S, J y ω - K ω))) μ ∧
    ∫ ω, (r * ∑ y ∈ S, (ψ y - t) * (2 * J y ω) - η * (2 * K ω) -
        w * (2 * (r * ∑ y ∈ S, J y ω - K ω))) ∂μ =
      r * ((∑ y ∈ S, (ψ y - t)) * (2 * u)) - η * (2 * v) -
        w * (2 * (r * (S.card * u) - v)) := by
  have h1 : ∀ y ∈ S, Integrable (fun ω => (ψ y - t) * (2 * J y ω)) μ :=
    fun y hy => ((hJ y hy).const_mul 2).const_mul _
  have hS1 : Integrable (fun ω => ∑ y ∈ S, (ψ y - t) * (2 * J y ω)) μ :=
    integrable_finsetSum S h1
  have hS2 : Integrable (fun ω => ∑ y ∈ S, J y ω) μ := integrable_finsetSum S hJ
  have hA : Integrable (fun ω => r * ∑ y ∈ S, (ψ y - t) * (2 * J y ω)) μ := hS1.const_mul r
  have hB : Integrable (fun ω => η * (2 * K ω)) μ := (hK.const_mul 2).const_mul η
  have hC : Integrable (fun ω => w * (2 * (r * ∑ y ∈ S, J y ω - K ω))) μ :=
    (((hS2.const_mul r).sub hK).const_mul 2).const_mul w
  have hAB : Integrable (fun ω => r * ∑ y ∈ S, (ψ y - t) * (2 * J y ω) - η * (2 * K ω)) μ :=
    hA.sub hB
  have hD : Integrable (fun ω => r * ∑ y ∈ S, J y ω - K ω) μ := (hS2.const_mul r).sub hK
  refine ⟨hAB.sub hC, ?_⟩
  have hEs : ∫ ω, ∑ y ∈ S, (ψ y - t) * (2 * J y ω) ∂μ = (∑ y ∈ S, (ψ y - t)) * (2 * u) := by
    rw [integral_finsetSum S h1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [integral_const_mul, integral_const_mul, hJm y hy]
  have hEJ : ∫ ω, ∑ y ∈ S, J y ω ∂μ = S.card * u := by
    rw [integral_finsetSum S hJ, Finset.sum_congr rfl hJm]
    simp
  have hED : ∫ ω, (r * ∑ y ∈ S, J y ω - K ω) ∂μ = r * (S.card * u) - v := by
    rw [integral_sub (hS2.const_mul r) hK, integral_const_mul, hEJ, hKm]
  rw [integral_sub hAB hC, integral_sub hA hB, integral_const_mul, hEs, integral_const_mul,
    integral_const_mul, hKm, integral_const_mul, integral_const_mul, hED]

/-- Reassembling the mean of the linear lower bound: with `2u = D + Δ`, `2v = D` and `N > 0`,
`N^{-1} (Σψ − N t)(2u) − η (2v) − w (2(N^{-1}(N u) − v)) = (N^{-1}Σψ − t)(D + Δ) − η D − w Δ`. -/
theorem cutoff_lower_mean_eq_of_two_mul_eq (N Sψ η t w u v D Δ : ℝ) (hN : 0 < N)
    (hu : 2 * u = D + Δ) (hv : 2 * v = D) :
    N⁻¹ * ((Sψ - N * t) * (2 * u)) - η * (2 * v) - w * (2 * (N⁻¹ * (N * u) - v)) =
      (N⁻¹ * Sψ - t) * (D + Δ) - η * D - w * Δ := by
  obtain rfl : D = 2 * v := hv.symm
  obtain rfl : Δ = 2 * u - 2 * v := by linarith
  field_simp
  ring

/-- **The mean of the linear lower bound**: with `|p| = 1`, `q = b_{k+j}^{-1} p`, `t = 2^{-d}/4`,
children of scale `k` in `□_{k+j}`, `η ≤ 2^{-d}/4` and `avg_y ψ_y ≥ 2^{-d} − η`, the lower bound is
integrable and its mean is at least `2^{-d}/4 · δ_{k+j} − K((a_k − a_{k+j}) + (b_k −
b_{k+j})/b_{k+j}²)` with `δ_{k+j} = a_{k+j} − b_{k+j}^{-1}` and `K = 2^{-d}/4 + 4·2^d C_ψ²` (each
`J` has mean `(a|p|² + b|q|²)/2 − p·q` by stationarity). -/
theorem integral_cutoffLowerLinear_ge {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M : ℝ} {c : Ω → Edge d → ℝ} (hc : ∀ ω e, 0 < c ω e)
    (hcm : ∀ e, Measurable fun ω => c ω e) (hst : IsEdgeShiftStationary (μ.map c))
    (hmom : MomentBound μ c M 1) {a b : ℕ → ℝ}
    (hab : ∀ n i j, ∫ ω, triadicA c hc n ω i j ∂μ = a n * (1 : Matrix (Fin d) (Fin d) ℝ) i j ∧
      ∫ ω, triadicB c hc n ω i j ∂μ = b n * (1 : Matrix (Fin d) (Fin d) ℝ) i j)
    (k j : ℕ) (p : Fin d → ℝ) (hp : p ⬝ᵥ p = 1) (hb : 0 < b (k + j))
    (ψc : (Fin d → ℕ) → ℝ) (η Cψ : ℝ) (hη : η ≤ (1 / 2 : ℝ) ^ d / 4)
    (hs : (1 / 2 : ℝ) ^ d - η ≤ (((3 ^ j : ℕ) : ℝ) ^ d)⁻¹ *
      ∑ y ∈ Fintype.piFinset (fun _ : Fin d => range (3 ^ j)), ψc y)
    (hD : 0 ≤ a (k + j) - (b (k + j))⁻¹)
    (hΔ : 0 ≤ a k - a (k + j) + (b k - b (k + j)) / b (k + j) ^ 2) :
    Integrable (fun ω => cutoffLowerLinear (c ω) (hc ω) (3 ^ k) (3 ^ j) p ((b (k + j))⁻¹ • p)
      ψc η ((1 / 2 : ℝ) ^ d / 4) Cψ) μ ∧
    (1 / 2 : ℝ) ^ d / 4 * (a (k + j) - (b (k + j))⁻¹) -
        ((1 / 2 : ℝ) ^ d / 4 + 4 * 2 ^ d * Cψ ^ 2) *
          (a k - a (k + j) + (b k - b (k + j)) / b (k + j) ^ 2) ≤
      ∫ ω, cutoffLowerLinear (c ω) (hc ω) (3 ^ k) (3 ^ j) p ((b (k + j))⁻¹ • p)
        ψc η ((1 / 2 : ℝ) ^ d / 4) Cψ ∂μ := by
  classical
  have hchild := fun y : Fin d → ℕ => integrable_jValue_and_integral_eq hc hcm hst hmom hab
    (fun i => ((3 ^ k : ℕ) : ℤ) * (y i : ℤ)) k p ((b (k + j))⁻¹ • p)
  have hparent : ∀ L : ℕ, L = 3 ^ (k + j) →
      Integrable (fun ω => jValue (c ω) 0 L (fun e _ => hc ω e) p ((b (k + j))⁻¹ • p)) μ ∧
        ∫ ω, jValue (c ω) 0 L (fun e _ => hc ω e) p ((b (k + j))⁻¹ • p) ∂μ =
          (a (k + j) * (p ⬝ᵥ p) + b (k + j) * (((b (k + j))⁻¹ • p) ⬝ᵥ ((b (k + j))⁻¹ • p))) / 2 -
            p ⬝ᵥ ((b (k + j))⁻¹ • p) := by
    intro L hL
    subst hL
    exact integrable_jValue_and_integral_eq hc hcm hst hmom hab 0 (k + j) p _
  have hpar := hparent (3 ^ k * 3 ^ j) (pow_add 3 k j).symm
  have key := integrable_and_integral_cutoff_linear_combination (μ := μ)
    (Fintype.piFinset fun _ : Fin d => range (3 ^ j))
    (fun y ω => jValue (c ω) (fun i => ((3 ^ k : ℕ) : ℤ) * (y i : ℤ)) (3 ^ k)
      (fun e _ => hc ω e) p ((b (k + j))⁻¹ • p))
    (fun ω => jValue (c ω) 0 (3 ^ k * 3 ^ j) (fun e _ => hc ω e) p ((b (k + j))⁻¹ • p))
    ((a k * (p ⬝ᵥ p) + b k * (((b (k + j))⁻¹ • p) ⬝ᵥ ((b (k + j))⁻¹ • p))) / 2 -
      p ⬝ᵥ ((b (k + j))⁻¹ • p))
    ((a (k + j) * (p ⬝ᵥ p) + b (k + j) * (((b (k + j))⁻¹ • p) ⬝ᵥ ((b (k + j))⁻¹ • p))) / 2 -
      p ⬝ᵥ ((b (k + j))⁻¹ • p))
    (((((3 ^ j : ℕ) : ℝ)) ^ d)⁻¹) η ((1 / 2 : ℝ) ^ d / 4) (Cψ ^ 2 / ((1 / 2 : ℝ) ^ d / 4)) ψc
    (fun y _ => (hchild y).1) hpar.1 (fun y _ => (hchild y).2) hpar.2
  refine ⟨key.1, ?_⟩
  have hN : (0 : ℝ) < (((3 ^ j : ℕ) : ℝ)) ^ d := by positivity
  have hcard : (((Fintype.piFinset fun _ : Fin d => range (3 ^ j)).card : ℕ) : ℝ) =
      (((3 ^ j : ℕ) : ℝ)) ^ d := by
    simp [Fintype.card_piFinset]
  have hsum : ∑ y ∈ Fintype.piFinset (fun _ : Fin d => range (3 ^ j)),
      (ψc y - (1 / 2 : ℝ) ^ d / 4) = ∑ y ∈ Fintype.piFinset (fun _ : Fin d => range (3 ^ j)),
        ψc y - (((3 ^ j : ℕ) : ℝ)) ^ d * ((1 / 2 : ℝ) ^ d / 4) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
  have hpp : ((b (k + j))⁻¹ • p) ⬝ᵥ ((b (k + j))⁻¹ • p) = ((b (k + j))⁻¹) ^ 2 := by
    rw [smul_dotProduct, dotProduct_smul, hp]
    simp [sq]
  have hpq : p ⬝ᵥ ((b (k + j))⁻¹ • p) = (b (k + j))⁻¹ := by
    rw [dotProduct_smul, hp]
    simp
  have hu : 2 * ((a k * (p ⬝ᵥ p) + b k * (((b (k + j))⁻¹ • p) ⬝ᵥ ((b (k + j))⁻¹ • p))) / 2 -
      p ⬝ᵥ ((b (k + j))⁻¹ • p)) = (a (k + j) - (b (k + j))⁻¹) +
        (a k - a (k + j) + (b k - b (k + j)) / b (k + j) ^ 2) := by
    rw [hp, hpp, hpq]
    field_simp
    ring
  have hv : 2 * ((a (k + j) * (p ⬝ᵥ p) +
      b (k + j) * (((b (k + j))⁻¹ • p) ⬝ᵥ ((b (k + j))⁻¹ • p))) / 2 -
      p ⬝ᵥ ((b (k + j))⁻¹ • p)) = a (k + j) - (b (k + j))⁻¹ := by
    rw [hp, hpp, hpq]
    field_simp
    ring
  have halg := cutoff_lower_mean_bound_le_of_le_half_pow (d := d)
    ((((3 ^ j : ℕ) : ℝ) ^ d)⁻¹ * ∑ y ∈ Fintype.piFinset (fun _ : Fin d => range (3 ^ j)), ψc y)
    η (a (k + j) - (b (k + j))⁻¹)
    (a k - a (k + j) + (b k - b (k + j)) / b (k + j) ^ 2) Cψ hη (by linarith) hD hΔ
  have hfin := key.2
  rw [hcard, hsum, cutoff_lower_mean_eq_of_two_mul_eq _ _ _ _ _ _ _ _ _ hN hu hv] at hfin
  exact halg.trans (le_of_eq hfin.symm)

end LatticeHC

end
