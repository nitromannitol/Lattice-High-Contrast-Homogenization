import LatticeHC.Support.AppendixA.DirichletHarmonic
import LatticeHC.Support.Lattice.Subdivision

/-!
# The additivity identity

AK25 (2.29)–(2.31) on the lattice: subdivide a lattice cube into children; if `φ` is harmonic in the
interior of the cube and each `ψ_y` is a critical point of the child functional `F_y(u) = −½ℰ_y(u) −
ℰ_y(p·x, u) + q·𝒢_y(u)` among functions harmonic in the child's interior, then `avg_y F_y(ψ_y) −
F_□(φ) = ½ avg_y ℰ_y(ψ_y − φ)`. The three pieces of the functional add over the subdivision because
the face weights add, and criticality gives `F_y(ψ_y) − F_y(φ) = ½ℰ_y(ψ_y − φ)`.
-/

open LatticeProb Matrix

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- The functional `F_□(u) = −½ ℰ_□(u) − ℰ_□(p·x, u) + q·𝒢_□(u)` of AK25 (2.9), whose maximum over
the functions harmonic in the interior of `□` is `J(□, p, q)`. -/
def jFunctional (c : Edge d → ℝ) (z : Site d) (L : ℕ) (p q : Fin d → ℝ) (u : Site d → ℝ) : ℝ :=
  -(cubeEnergy c z L u / 2) - cubeBilin c z L (affine p) u + q ⬝ᵥ cubeMeanGrad z L u

/-- The pairing of `q` with the mean gradient is additive in subtraction form. -/
theorem dotProduct_cubeMeanGrad_sub (z : Site d) (L : ℕ) (q : Fin d → ℝ) (u v : Site d → ℝ) :
    q ⬝ᵥ cubeMeanGrad z L (fun x => u x - v x) =
      q ⬝ᵥ cubeMeanGrad z L u - q ⬝ᵥ cubeMeanGrad z L v := by
  rw [dotProduct_cubeMeanGrad_eq_sum_edgesOf, dotProduct_cubeMeanGrad_eq_sum_edgesOf,
    dotProduct_cubeMeanGrad_eq_sum_edgesOf, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun e _ => by ring

/-- The bilinear energy is additive in its second slot, in subtraction form. -/
theorem cubeBilin_sub_right (c : Edge d → ℝ) (z : Site d) (L : ℕ) (u v w : Site d → ℝ) :
    cubeBilin c z L u (fun x => v x - w x) = cubeBilin c z L u v - cubeBilin c z L u w := by
  unfold cubeBilin
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun e _ => by ring

/-- The conductance Laplacian is additive in subtraction form. -/
theorem condLaplacian_sub (c : Edge d → ℝ) (f g : Site d → ℝ) (x : Site d) :
    condLaplacian c (fun x => f x - g x) x = condLaplacian c f x - condLaplacian c g x := by
  unfold condLaplacian
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- A vertex of a subcube off the vertex boundary of the subcube is off the vertex boundary of the
big cube: all its neighbours lie in the subcube, hence in the big cube. -/
theorem not_mem_vertexBoundary_of_subset {z z' : Site d} {L L' : ℕ} {x : Site d}
    (hsub : latticeCube z' L' ⊆ latticeCube z L) (hx : x ∈ latticeCube z' L')
    (hb : x ∉ vertexBoundary z' L') : x ∉ vertexBoundary z L := by
  classical
  intro h
  simp only [vertexBoundary, Finset.mem_filter] at h hb
  obtain ⟨-, y, hy, hy'⟩ := h
  exact hb ⟨hx, y, hy, fun hyc => hy' (hsub hyc)⟩

/-- The averages over the children of the face-weighted edge sums add up to the face-weighted edge
sum over the big cube, with the normalizations `m^{-d}`, `N^{-d}` and `(m N)^{-d}`. -/
theorem avg_children_weighted_sum (Z : Site d) (m N : ℕ) (hm : 1 ≤ m) (hN : 1 ≤ N)
    (f : Edge d → ℝ) :
    ((N : ℝ) ^ d)⁻¹ * ∑ y ∈ Fintype.piFinset (fun _ : Fin d => Finset.range N),
        ((m : ℝ) ^ d)⁻¹ * ∑ e ∈ edgesOf (Z + fun i => (m : ℤ) * (y i : ℤ)) m,
          faceWeight (Z + fun i => (m : ℤ) * (y i : ℤ)) m e * f e =
      (((m * N : ℕ) : ℝ) ^ d)⁻¹ * ∑ e ∈ edgesOf Z (m * N), faceWeight Z (m * N) e * f e := by
  have h : (((m * N : ℕ) : ℝ) ^ d)⁻¹ = ((N : ℝ) ^ d)⁻¹ * ((m : ℝ) ^ d)⁻¹ := by
    push_cast
    rw [mul_pow, mul_inv, mul_comm]
  rw [h, sum_weighted_edgesOf_children Z m N hm hN f, ← Finset.mul_sum, mul_assoc]

/-- The energy of `□` is the average of the energies of its children. -/
theorem avg_cubeEnergy_children (c : Edge d → ℝ) (Z : Site d) (m N : ℕ) (hm : 1 ≤ m)
    (hN : 1 ≤ N) (u : Site d → ℝ) :
    ((N : ℝ) ^ d)⁻¹ * ∑ y ∈ Fintype.piFinset (fun _ : Fin d => Finset.range N),
        cubeEnergy c (Z + fun i => (m : ℤ) * (y i : ℤ)) m u = cubeEnergy c Z (m * N) u := by
  have h := avg_children_weighted_sum Z m N hm hN (fun e => c e * (u e.tgt - u e.src) ^ 2)
  simp only [cubeEnergy, mul_assoc]
  exact h

/-- The bilinear energy of `□` is the average of the bilinear energies of its children. -/
theorem avg_cubeBilin_children (c : Edge d → ℝ) (Z : Site d) (m N : ℕ) (hm : 1 ≤ m)
    (hN : 1 ≤ N) (u v : Site d → ℝ) :
    ((N : ℝ) ^ d)⁻¹ * ∑ y ∈ Fintype.piFinset (fun _ : Fin d => Finset.range N),
        cubeBilin c (Z + fun i => (m : ℤ) * (y i : ℤ)) m u v = cubeBilin c Z (m * N) u v := by
  have h := avg_children_weighted_sum Z m N hm hN
    (fun e => c e * ((u e.tgt - u e.src) * (v e.tgt - v e.src)))
  simp only [cubeBilin, mul_assoc]
  exact h

/-- The pairing of `q` with the mean gradient of `□` is the average of those of its children. -/
theorem avg_dotProduct_cubeMeanGrad_children (Z : Site d) (m N : ℕ) (hm : 1 ≤ m) (hN : 1 ≤ N)
    (q : Fin d → ℝ) (u : Site d → ℝ) :
    ((N : ℝ) ^ d)⁻¹ * ∑ y ∈ Fintype.piFinset (fun _ : Fin d => Finset.range N),
        q ⬝ᵥ cubeMeanGrad (Z + fun i => (m : ℤ) * (y i : ℤ)) m u =
      q ⬝ᵥ cubeMeanGrad Z (m * N) u := by
  have h := avg_children_weighted_sum Z m N hm hN (fun e => q e.2 * (u e.tgt - u e.src))
  simp only [dotProduct_cubeMeanGrad_eq_sum_edgesOf]
  exact h

/-- The functional `F` of `□` is the average of the functionals `F` of its children, for every
function `u`. -/
theorem avg_jFunctional_children (c : Edge d → ℝ) (Z : Site d) (m N : ℕ) (hm : 1 ≤ m)
    (hN : 1 ≤ N) (p q : Fin d → ℝ) (u : Site d → ℝ) :
    ((N : ℝ) ^ d)⁻¹ * ∑ y ∈ Fintype.piFinset (fun _ : Fin d => Finset.range N),
        jFunctional c (Z + fun i => (m : ℤ) * (y i : ℤ)) m p q u =
      jFunctional c Z (m * N) p q u := by
  have hA := avg_cubeEnergy_children c Z m N hm hN u
  have hB := avg_cubeBilin_children c Z m N hm hN (affine p) u
  have hC := avg_dotProduct_cubeMeanGrad_children Z m N hm hN q u
  unfold jFunctional
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    ← Finset.sum_div]
  linear_combination (-1 / 2 : ℝ) * hA - hB + hC

/-- **Criticality gives the energy of the difference.** If `φ` and `ψ` are harmonic in the interior
of the cube and `ψ` is a critical point of `F` among such functions, then
`F(ψ) - F(φ) = ½ ℰ(ψ - φ)`: test the criticality with the harmonic function `φ - ψ`. -/
theorem jFunctional_sub_eq_of_critical (c : Edge d → ℝ) (z : Site d) (L : ℕ) (p q : Fin d → ℝ)
    (φ ψ : Site d → ℝ)
    (hφ : ∀ x ∈ latticeCube z L, x ∉ vertexBoundary z L → condLaplacian c φ x = 0)
    (hψh : ∀ x ∈ latticeCube z L, x ∉ vertexBoundary z L → condLaplacian c ψ x = 0)
    (hψ : ∀ v : Site d → ℝ,
      (∀ x ∈ latticeCube z L, x ∉ vertexBoundary z L → condLaplacian c v x = 0) →
      -cubeBilin c z L ψ v - cubeBilin c z L (affine p) v + q ⬝ᵥ cubeMeanGrad z L v = 0) :
    jFunctional c z L p q ψ - jFunctional c z L p q φ =
      cubeEnergy c z L (fun x => ψ x - φ x) / 2 := by
  have hv : ∀ x ∈ latticeCube z L, x ∉ vertexBoundary z L →
      condLaplacian c (fun x => φ x - ψ x) x = 0 := fun x hx hxb => by
    rw [condLaplacian_sub, hφ x hx hxb, hψh x hx hxb, sub_self]
  have h := hψ _ hv
  rw [cubeBilin_sub_right, cubeBilin_sub_right, dotProduct_cubeMeanGrad_sub,
    cubeBilin_self] at h
  unfold jFunctional
  rw [cubeEnergy_sub_eq]
  linarith

/-- **The additivity identity** (AK25 (2.29)–(2.31) on the lattice): subdivide
`□ = Z + {0, …, mN}^d` into its children `Z + m y + {0, …, m}^d`. If `φ` is harmonic in the
interior of `□` and each `ψ_y` is harmonic in the interior of its child and a critical point of
`F_child` among such functions, then `avg_y F_y(ψ_y) − F_□(φ) = ½ avg_y ℰ_y(ψ_y − φ)` (the
face weights add, so `avg_y F_y(φ) = F_□(φ)`, and `F_y(ψ_y) − F_y(φ) = ½ ℰ_y(ψ_y − φ)` by
criticality). -/
theorem avg_jFunctional_sub_eq (c : Edge d → ℝ) (Z : Site d) (m N : ℕ) (hm : 1 ≤ m)
    (hN : 1 ≤ N) (p q : Fin d → ℝ) (φ : Site d → ℝ) (ψ : (Fin d → ℕ) → Site d → ℝ)
    (hφ : ∀ x ∈ latticeCube Z (m * N), x ∉ vertexBoundary Z (m * N) →
      condLaplacian c φ x = 0)
    (hψh : ∀ y, ∀ x ∈ latticeCube (Z + fun i => (m : ℤ) * (y i : ℤ)) m,
      x ∉ vertexBoundary (Z + fun i => (m : ℤ) * (y i : ℤ)) m → condLaplacian c (ψ y) x = 0)
    (hψ : ∀ y (v : Site d → ℝ),
      (∀ x ∈ latticeCube (Z + fun i => (m : ℤ) * (y i : ℤ)) m,
        x ∉ vertexBoundary (Z + fun i => (m : ℤ) * (y i : ℤ)) m → condLaplacian c v x = 0) →
      -cubeBilin c (Z + fun i => (m : ℤ) * (y i : ℤ)) m (ψ y) v -
          cubeBilin c (Z + fun i => (m : ℤ) * (y i : ℤ)) m (affine p) v +
        q ⬝ᵥ cubeMeanGrad (Z + fun i => (m : ℤ) * (y i : ℤ)) m v = 0) :
    ((N : ℝ) ^ d)⁻¹ * ∑ y ∈ Fintype.piFinset (fun _ : Fin d => Finset.range N),
        jFunctional c (Z + fun i => (m : ℤ) * (y i : ℤ)) m p q (ψ y) -
      jFunctional c Z (m * N) p q φ =
    ((N : ℝ) ^ d)⁻¹ * ∑ y ∈ Fintype.piFinset (fun _ : Fin d => Finset.range N),
        cubeEnergy c (Z + fun i => (m : ℤ) * (y i : ℤ)) m (fun x => ψ y x - φ x) / 2 := by
  classical
  have hsub : ∀ y ∈ Fintype.piFinset (fun _ : Fin d => Finset.range N),
      jFunctional c (Z + fun i => (m : ℤ) * (y i : ℤ)) m p q (ψ y) -
        jFunctional c (Z + fun i => (m : ℤ) * (y i : ℤ)) m p q φ =
      cubeEnergy c (Z + fun i => (m : ℤ) * (y i : ℤ)) m (fun x => ψ y x - φ x) / 2 := by
    intro y hy
    refine jFunctional_sub_eq_of_critical c _ m p q φ (ψ y) (fun x hx hxb => ?_) (hψh y) (hψ y)
    exact hφ x (latticeCube_subdivision_child_subset Z m N hy hx)
      (not_mem_vertexBoundary_of_subset (latticeCube_subdivision_child_subset Z m N hy) hx hxb)
  rw [← avg_jFunctional_children c Z m N hm hN p q φ, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl hsub

end LatticeHC

end
