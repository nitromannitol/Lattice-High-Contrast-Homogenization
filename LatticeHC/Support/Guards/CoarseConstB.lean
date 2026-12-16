import LatticeHC.Support.AppendixA.CoarseDuality
import LatticeHC.Support.AppendixA.DirichletHarmonic
import LatticeHC.Support.AppendixA.OptimizerPair
import LatticeHC.Support.Guards.CoarseConstA

/-!
# The coarse-grained matrix `B_□` of a constant conductance field

For constant conductances `c ≡ κ`, the coarse-grained matrix `B_□` is `κ⁻¹ · Id` (Appendix A.1
(`ss:coarse-def`)). With `A_□ = κ · Id` (`coarseA_const`), the gap `δ = A_□ − B_□⁻¹` of a constant
field vanishes identically, which is the precise sense in which the constant non-vacuity witness
is degenerate.

The Neumann maximizer of `q` is the affine function with slope `κ⁻¹ q`: its mean gradient is
`κ⁻¹ q` and its energy is `κ⁻¹ |q|²`, so the value `2 q · 𝒢_□(u) − ℰ_□(u)` is `κ⁻¹ |q|²` there.
The matching upper bound is the completion of squares
`κ⁻¹ |q|² − (2 q · 𝒢_□(u) − ℰ_□(u)) = ℰ_□(u − κ⁻¹ q · x) ≥ 0`.
-/

namespace LatticeHC

open LatticeProb Matrix

noncomputable section

variable {d : ℕ}

/-- The bilinear energy of affine data against a function is the pairing of the slope with the mean
gradient, times the conductance: `ℰ_□(p · x, u) = κ (p · 𝒢_□(u))`. -/
theorem cubeBilin_const_affine_eq (κ : ℝ) (z : Site d) (L : ℕ) (p : Fin d → ℝ)
    (u : Site d → ℝ) :
    cubeBilin (fun _ : Edge d => κ) z L (affine p) u = κ * (p ⬝ᵥ cubeMeanGrad z L u) := by
  have hsum : (∑ e ∈ edgesOf z L, faceWeight z L e * κ *
        ((affine p e.tgt - affine p e.src) * (u e.tgt - u e.src))) =
      κ * ∑ e ∈ edgesOf z L, faceWeight z L e * (p e.2 * (u e.tgt - u e.src)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [affine_tgt_sub_affine_src]
    ring
  rw [cubeBilin, dotProduct_cubeMeanGrad_eq_sum_edgesOf, hsum]
  ring

/-- The completion of squares for the Neumann functional of a constant field:
`κ⁻¹ |q|² − (2 q · 𝒢_□(u) − ℰ_□(u)) = ℰ_□(u − κ⁻¹ q · x)`. -/
theorem const_neumann_identity (κ : ℝ) (hκ : 0 < κ) (z : Site d) {L : ℕ} (hL : 1 ≤ L)
    (q : Fin d → ℝ) (u : Site d → ℝ) :
    κ⁻¹ * ∑ j, (q j) ^ 2 - (2 * (q ⬝ᵥ cubeMeanGrad z L u) -
      cubeEnergy (fun _ : Edge d => κ) z L u) =
    cubeEnergy (fun _ : Edge d => κ) z L (fun x => u x - affine (κ⁻¹ • q) x) := by
  let p : Fin d → ℝ := κ⁻¹ • q
  have hq : q = κ • p := by
    funext j
    simp only [p, Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hκ.ne', one_mul]
  have h1 : κ⁻¹ * ∑ j, (q j) ^ 2 = cubeEnergy (fun _ : Edge d => κ) z L (affine p) := by
    rw [cubeEnergy_const_affine κ z hL p, hq]
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp [hκ.ne']
  have h2 : 2 * (q ⬝ᵥ cubeMeanGrad z L u) =
      2 * cubeBilin (fun _ : Edge d => κ) z L (affine p) u := by
    rw [cubeBilin_const_affine_eq, hq]
    simp only [Pi.smul_apply, smul_eq_mul, dotProduct, Finset.mul_sum]
    ring_nf
  rw [h1, h2, cubeEnergy_sub_eq, cubeBilin_comm]
  dsimp only [p]
  ring_nf

/-- The quadratic form of the coarse-grained matrix of a constant field: `q · B_□ q = κ⁻¹ |q|²`. -/
theorem dotProduct_coarseB_const (κ : ℝ) (hκ : 0 < κ) (z : Site d) {L : ℕ} (hL : 1 ≤ L)
    (hc : ∀ e ∈ edgesOf z L, 0 < (fun _ : Edge d => κ) e) (q : Fin d → ℝ) :
    q ⬝ᵥ (coarseB (fun _ : Edge d => κ) z L hc *ᵥ q) = κ⁻¹ * ∑ j, (q j) ^ 2 := by
  have hspec := (coarseB_spec (fun _ : Edge d => κ) z L hc).2 q
  refine le_antisymm ?_ ?_
  · obtain ⟨u, hu⟩ := hspec.1
    rw [hu]
    have hid := const_neumann_identity κ hκ z hL q u
    have hnn := cubeEnergy_nonneg (fun _ : Edge d => κ) z L (fun _ _ => hκ)
      (fun x => u x - affine (κ⁻¹ • q) x)
    linarith
  · refine hspec.2 ⟨affine (κ⁻¹ • q), ?_⟩
    have h𝒢 : cubeMeanGrad z L (affine (κ⁻¹ • q)) = κ⁻¹ • q :=
      cubeMeanGrad_eq_of_boundary z hL (κ⁻¹ • q) _ fun _ _ => rfl
    rw [h𝒢, cubeEnergy_const_affine κ z hL (κ⁻¹ • q)]
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp [hκ.ne']
    ring

/-- **The coarse-grained matrix of a constant field** (Appendix A.1 (`ss:coarse-def`)):
`B_□ = κ⁻¹ · Id`. -/
theorem coarseB_const (κ : ℝ) (hκ : 0 < κ) (z : Site d) {L : ℕ} (hL : 1 ≤ L)
    (hc : ∀ e ∈ edgesOf z L, 0 < (fun _ : Edge d => κ) e) :
    coarseB (fun _ : Edge d => κ) z L hc = κ⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  refine eq_of_dotProduct_eq_symm (coarseB_spec _ z L hc).1 ?_ fun q => ?_
  · ext i j
    simp [Matrix.transpose_apply, Matrix.one_apply, eq_comm]
  · rw [dotProduct_coarseB_const κ hκ z hL hc q, Matrix.smul_mulVec, dotProduct,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, sq]
    ring

end

end LatticeHC
