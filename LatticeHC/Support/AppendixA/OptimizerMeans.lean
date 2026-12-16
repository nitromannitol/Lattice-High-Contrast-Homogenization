import LatticeHC.Support.AppendixA.OptimizerPair
import LatticeHC.Support.WeakNorm.BlockMean

/-!
# The mean gradient and mean flux of the optimizers

For an optimizer pair on a lattice cube,
the mean gradient of the Neumann maximizer is `B_□ q` and the mean flux of the Dirichlet minimizer
is `A_□ p`: the first variations of the characterizations of `B_□` (along `q + t q'`) and of `A_□`
(along `u_D + t p'·x`) vanish, `A_□` and `B_□` being symmetric.
-/

open LatticeProb Matrix

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- A symmetric matrix has a symmetric quadratic pairing: `v · A w = w · A v`. -/
theorem dotProduct_mulVec_comm_of_isSymm {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm)
    (v w : Fin d → ℝ) : v ⬝ᵥ (A *ᵥ w) = w ⬝ᵥ (A *ᵥ v) := by
  rw [dotProduct_mulVec, ← Matrix.vecMul_transpose, hA.eq, dotProduct_comm]

/-- The affine function is linear in its slope: `(p + t p')·x = p·x + t (p'·x)`. -/
theorem affine_add_smul (p p' : Fin d → ℝ) (t : ℝ) (x : Site d) :
    affine (p + t • p') x = affine p x + t * affine p' x := by
  simp only [affine, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The `j`-th component of the block mean of the flux `c∇u` is the bilinear energy of `u` against
the affine function `x_j`: `(c∇u)_□ · e_j = ℰ_□(u, x_j)`. -/
theorem blockMean_flux_apply_eq_cubeBilin_affine (c : Edge d → ℝ) (z : Site d) (L : ℕ)
    (u : Site d → ℝ) (j : Fin d) :
    blockMean z L (fun e => c e * (u e.tgt - u e.src)) j =
      cubeBilin c z L u (affine (Pi.single j 1)) := by
  classical
  unfold blockMean cubeBilin
  congr 1
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [affine_tgt_sub_src, Pi.single_apply]
  by_cases hj : e.2 = j <;> simp [hj]
  ring

/-- **The mean gradient of the Neumann maximizer is `B_□ q`**:
`t ↦ (q + t q')·B(q + t q') − 2(q + t q')·𝒢(u_N) + ℰ(u_N)` is nonnegative (the
characterization of `B_□`) and vanishes at `t = 0`, so its linear coefficient
`2q'·(Bq − 𝒢(u_N))` vanishes (`B_□` is symmetric). -/
theorem IsOptimizerPair.cubeMeanGrad_neumann {c : Edge d → ℝ} {z : Site d} {L : ℕ}
    {hc : ∀ e ∈ edgesOf z L, 0 < c e} {p q : Fin d → ℝ} {uN uD : Site d → ℝ}
    (h : IsOptimizerPair c z L hc p q uN uD) :
    cubeMeanGrad z L uN = coarseB c z L hc *ᵥ q := by
  classical
  obtain ⟨hB, hBmax⟩ := coarseB_spec c z L hc
  have hlin : ∀ q' : Fin d → ℝ, q' ⬝ᵥ cubeMeanGrad z L uN = q' ⬝ᵥ (coarseB c z L hc *ᵥ q) := by
    intro q'
    have hzero : ∀ t : ℝ, 2 * t * (q' ⬝ᵥ cubeMeanGrad z L uN - q' ⬝ᵥ (coarseB c z L hc *ᵥ q)) -
        t ^ 2 * (q' ⬝ᵥ (coarseB c z L hc *ᵥ q')) ≤ 0 := by
      intro t
      have h1 := (hBmax (q + t • q')).2 ⟨uN, rfl⟩
      have h2 : cubeEnergy c z L uN = q ⬝ᵥ cubeMeanGrad z L uN := by
        rw [← cubeBilin_self, h.1 uN]
      have h3 := dotProduct_mulVec_comm_of_isSymm hB q q'
      simp only [add_dotProduct, smul_dotProduct, dotProduct_add, dotProduct_smul,
        Matrix.mulVec_add, Matrix.mulVec_smul, smul_eq_mul, h3] at h1
      linarith [h1, h2, h.2.1]
    have h0 := eq_zero_of_forall_two_mul_sub_sq_mul_le_zero _ _ hzero
    linarith
  funext j
  have h1 := hlin (Pi.single j 1)
  rw [dotProduct_comm, dotProduct_single_one] at h1
  rw [h1, dotProduct_comm, dotProduct_single_one]

/-- **The mean flux of the Dirichlet minimizer is `A_□ p`**:
`u_D + t (p'·x)` has the boundary values of `(p + t p')·x`, so
`ℰ(u_D + t p'·x) − (p + t p')·A(p + t p') ≥ 0` vanishes at `t = 0` and its linear coefficient
`2(ℰ(u_D, p'·x) − p'·A p)` vanishes; `ℰ(u_D, p'·x) = p'·(c∇u_D)_□`. -/
theorem IsOptimizerPair.blockMean_flux_dirichlet {c : Edge d → ℝ} {z : Site d} {L : ℕ}
    {hc : ∀ e ∈ edgesOf z L, 0 < c e} {p q : Fin d → ℝ} {uN uD : Site d → ℝ}
    (h : IsOptimizerPair c z L hc p q uN uD) :
    blockMean z L (fun e => c e * (uD e.tgt - uD e.src)) = coarseA c z L hc *ᵥ p := by
  classical
  obtain ⟨hA, hAmin⟩ := coarseA_spec c z L hc
  have hlin : ∀ p' : Fin d → ℝ,
      cubeBilin c z L uD (affine p') = p' ⬝ᵥ (coarseA c z L hc *ᵥ p) := by
    intro p'
    have hzero : ∀ t : ℝ, 2 * t * (p' ⬝ᵥ (coarseA c z L hc *ᵥ p) - cubeBilin c z L uD (affine p')) -
        t ^ 2 * (cubeEnergy c z L (affine p') - p' ⬝ᵥ (coarseA c z L hc *ᵥ p')) ≤ 0 := by
      intro t
      have h1 := (hAmin (p + t • p')).2
        ⟨fun x => uD x + t * affine p' x, fun x hx => by
          simp only [h.2.2.1 x hx, affine_add_smul], rfl⟩
      rw [cubeEnergy_add_smul_fun, h.2.2.2.1] at h1
      have h3 := dotProduct_mulVec_comm_of_isSymm hA p p'
      simp only [add_dotProduct, smul_dotProduct, dotProduct_add, dotProduct_smul,
        Matrix.mulVec_add, Matrix.mulVec_smul, smul_eq_mul, h3] at h1
      linarith [h1]
    have h0 := eq_zero_of_forall_two_mul_sub_sq_mul_le_zero _ _ hzero
    linarith
  funext j
  rw [blockMean_flux_apply_eq_cubeBilin_affine, hlin, dotProduct_comm, dotProduct_single_one]

end LatticeHC

end
