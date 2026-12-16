import LatticeHC.Support.AppendixA.DiffusivityIdentification
import LatticeHC.Support.AppendixA.DirichletHarmonic
import LatticeHC.Support.AppendixA.FaceWeight
import LatticeHC.Support.Guards.UnitCubeEnergy

/-!
# The coarse-grained matrix `A_□` of a constant conductance field

For constant conductances `c ≡ κ`, the coarse-grained matrix `A_□` is `κ · Id` (Appendix A.1
(`ss:coarse-def`): "for constant conductances, `A_□` and `B_□⁻¹` both equal the constant times
`Id`"). This file proves the `A_□` half. It is the precise sense in which a constant-field
non-vacuity witness is degenerate: the gap `δ` between `A_□` and the inverse of `B_□` vanishes
identically.

The proof has three steps.
* An affine function is harmonic for constant conductances (`condLaplacian_const_affine`), so by
  Green's formula it is orthogonal, for the bilinear energy, to every function vanishing on the
  vertex boundary.
* Its energy is `κ |p|²` (`cubeEnergy_const_affine`), since the face weights of the edges parallel
  to `e_j` sum to `L^d` (`sum_faceWeight_eq`).
* Hence the affine function is itself a minimizer for the boundary data `p · x`
  (`cubeEnergy_const_affine_le`), so `p · A_□ p = κ |p|²` (`dotProduct_coarseA_const`), and a
  symmetric matrix is determined by its quadratic form.
-/

namespace LatticeHC

open LatticeProb Matrix

noncomputable section

variable {d : ℕ}

/-- An affine function is harmonic for constant conductances: the two neighbours in each direction
contribute `-p j` and `+p j`. -/
theorem condLaplacian_const_affine (κ : ℝ) (p : Fin d → ℝ) (x : Site d) :
    condLaplacian (fun _ : Edge d => κ) (affine p) x = 0 := by
  unfold condLaplacian
  refine Finset.sum_eq_zero fun j _ => ?_
  have h1 : affine p x - affine p (x + unit j) = -p j := by
    have h := affine_tgt_sub_affine_src p (x, j)
    simp only [Edge.tgt, Edge.src] at h
    linarith
  have h2 : affine p x - affine p (x - unit j) = p j := by
    have h := affine_tgt_sub_affine_src p (x - unit j, j)
    simp only [Edge.tgt, Edge.src, sub_add_cancel] at h
    linarith
  rw [h1, h2]
  ring

/-- The energy of affine data for constant conductances is `κ |p|²`. -/
theorem cubeEnergy_const_affine (κ : ℝ) (z : Site d) {L : ℕ} (hL : 1 ≤ L) (p : Fin d → ℝ) :
    cubeEnergy (fun _ : Edge d => κ) z L (affine p) = κ * ∑ j, (p j) ^ 2 := by
  have hLd : ((L : ℝ) ^ d) ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast Nat.one_le_iff_ne_zero.mp hL)
  have hfiber : ∀ j : Fin d,
      ∑ e ∈ (edgesOf z L).filter (fun e => e.2 = j), faceWeight z L e * κ * (p e.2) ^ 2 =
        (L : ℝ) ^ d * (κ * (p j) ^ 2) := fun j => by
    rw [Finset.sum_congr rfl (g := fun e => faceWeight z L e * (κ * (p j) ^ 2)) fun e he => by
      rw [(Finset.mem_filter.1 he).2]
      ring, ← Finset.sum_mul, sum_faceWeight_eq z hL j]
  unfold cubeEnergy
  simp only [affine_tgt_sub_affine_src]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun e : Edge d => e.2) (t := Finset.univ)
    (fun e _ => Finset.mem_univ _)]
  simp only [hfiber]
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ hLd, one_mul]

/-- For constant conductances, affine data minimizes the energy among functions with the same
boundary values on the vertex boundary: the difference vanishes on the vertex boundary and the
affine function is harmonic, so Green's formula kills the cross term. -/
theorem cubeEnergy_const_affine_le (κ : ℝ) (hκ : 0 < κ) (z : Site d) {L : ℕ} (p : Fin d → ℝ)
    (u : Site d → ℝ) (hu : ∀ x ∈ vertexBoundary z L, u x = affine p x) :
    cubeEnergy (fun _ : Edge d => κ) z L (affine p) ≤ cubeEnergy (fun _ : Edge d => κ) z L u := by
  have hw : ∀ x ∈ vertexBoundary z L, (fun x => u x - affine p x) x = 0 := fun x hx => by
    simp only [hu x hx, sub_self]
  have h0 := cubeBilin_eq_zero_of_harmonic (fun _ : Edge d => κ) z L _ (affine p) hw
    (fun x _ _ => condLaplacian_const_affine κ p x)
  rw [cubeBilin_sub_left, cubeBilin_self] at h0
  have h1 := cubeEnergy_nonneg (fun _ : Edge d => κ) z L (fun _ _ => hκ)
    (fun x => u x - affine p x)
  rw [cubeEnergy_sub_eq] at h1
  linarith

/-- The quadratic form of the coarse-grained matrix of a constant field: `p · A_□ p = κ |p|²`. -/
theorem dotProduct_coarseA_const (κ : ℝ) (hκ : 0 < κ) (z : Site d) {L : ℕ} (hL : 1 ≤ L)
    (hc : ∀ e ∈ edgesOf z L, 0 < (fun _ : Edge d => κ) e) (p : Fin d → ℝ) :
    p ⬝ᵥ (coarseA (fun _ : Edge d => κ) z L hc *ᵥ p) = κ * ∑ j, (p j) ^ 2 := by
  have hspec := (coarseA_spec (fun _ : Edge d => κ) z L hc).2 p
  refine le_antisymm (hspec.2 ⟨affine p, fun _ _ => rfl, (cubeEnergy_const_affine κ z hL p).symm⟩)
    ?_
  obtain ⟨u, hu, hE⟩ := hspec.1
  rw [hE, ← cubeEnergy_const_affine κ z hL p]
  exact cubeEnergy_const_affine_le κ hκ z p u hu

/-- **The coarse-grained matrix of a constant field** (Appendix A.1 (`ss:coarse-def`)):
`A_□ = κ · Id`. -/
theorem coarseA_const (κ : ℝ) (hκ : 0 < κ) (z : Site d) {L : ℕ} (hL : 1 ≤ L)
    (hc : ∀ e ∈ edgesOf z L, 0 < (fun _ : Edge d => κ) e) :
    coarseA (fun _ : Edge d => κ) z L hc = κ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  refine eq_of_dotProduct_eq_symm (coarseA_spec _ z L hc).1 ?_ fun p => ?_
  · ext i j
    simp [Matrix.transpose_apply, Matrix.one_apply, eq_comm]
  · rw [dotProduct_coarseA_const κ hκ z hL hc p]
    rw [Matrix.smul_mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, sq]
    ring

end

end LatticeHC
