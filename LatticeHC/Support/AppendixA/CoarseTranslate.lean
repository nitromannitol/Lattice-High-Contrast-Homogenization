import LatticeHC.Support.AppendixA.CoarseDefs
import LatticeHC.Support.Lattice.Membership
import LatticeHC.Support.AppendixA.FaceWeight
import LatticeHC.Support.AppendixA.Sandwich

/-!
# Translation covariance of the coarse-grained matrices

The coarse-grained matrices `A_□` and `B_□` of the cube `z + □` for the conductances `c` are those
of
`□` for the translated conductances (Appendix A, `e:energy`, `e:AB`).
-/

universe u

open MeasureTheory ProbabilityTheory Filter Topology LatticeProb Matrix
open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- A translate of a site lies in the cube `z + {0, …, L}^d` exactly when the site lies in
`{0, …, L}^d`. -/
private lemma add_mem_latticeCube_iff (z x : Site d) (L : ℕ) :
    z + x ∈ latticeCube z L ↔ x ∈ latticeCube 0 L := by
  simp only [mem_latticeCube_iff_coord, Pi.add_apply, Pi.zero_apply, zero_add]
  refine forall_congr' fun i => ?_
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> omega

/-- The neighbours of `z + x` are the translates by `z` of the neighbours of `x`. -/
private lemma add_mem_nbrFinset_iff (z x y : Site d) :
    z + y ∈ nbrFinset (z + x) ↔ y ∈ nbrFinset x := by
  simp only [nbrFinset, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, add_sub_assoc, add_assoc, add_right_inj]

/-- A translate of a site lies in the vertex boundary of `z + □` exactly when the site lies in the
vertex boundary of `□`. -/
private lemma add_mem_vertexBoundary_iff (z x : Site d) (L : ℕ) :
    z + x ∈ vertexBoundary z L ↔ x ∈ vertexBoundary 0 L := by
  simp only [vertexBoundary, Finset.mem_filter, add_mem_latticeCube_iff]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨y, hy, hyc⟩
    refine ⟨y - z, ?_, ?_⟩
    · rw [← add_mem_nbrFinset_iff z x]
      simpa using hy
    · rw [← add_mem_latticeCube_iff z]
      simpa using hyc
  · rintro ⟨y, hy, hyc⟩
    exact ⟨z + y, (add_mem_nbrFinset_iff z x y).2 hy,
      fun h => hyc ((add_mem_latticeCube_iff z y L).1 h)⟩

/-- The affine function is additive in the point: `p · (z + x) = p · x + p · z`. -/
private lemma affine_add (p : Fin d → ℝ) (z x : Site d) :
    affine p (z + x) = affine p x + affine p z := by
  simp only [affine, Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]
  ring

/-- The energy of a translated competitor on the translated cube. -/
private lemma cubeEnergy_translate (c : Edge d → ℝ) (z : Site d) (L : ℕ) (u : Site d → ℝ) :
    cubeEnergy c z L u = cubeEnergy (shiftEdgeField z c) 0 L (fun x => u (z + x)) := by
  unfold cubeEnergy
  have hsum := sum_edgesOf_translate z 0 L
  have hw := faceWeight_translate z 0 L
  simp only [add_zero] at hsum hw
  rw [hsum]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [hw]
  simp only [shiftEdgeField, Edge.tgt, Edge.src, add_assoc]

/-- The mean gradient of a translated competitor on the translated cube. -/
private lemma cubeMeanGrad_translate (z : Site d) (L : ℕ) (u : Site d → ℝ) :
    cubeMeanGrad z L u = cubeMeanGrad 0 L (fun x => u (z + x)) := by
  funext j
  unfold cubeMeanGrad
  congr 1
  have hsum := sum_edgesOf_translate z 0 L
  have hw := faceWeight_translate z 0 L
  simp only [add_zero] at hsum hw
  rw [Finset.sum_filter, Finset.sum_filter, hsum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [hw]
  simp only [Edge.tgt, Edge.src, add_assoc]

/-- Adding a constant to a competitor does not change its energy. -/
private lemma cubeEnergy_add_const (c : Edge d → ℝ) (z : Site d) (L : ℕ) (u : Site d → ℝ)
    (k : ℝ) : cubeEnergy c z L (fun x => u x + k) = cubeEnergy c z L u := by
  simp only [cubeEnergy, add_sub_add_right_eq_sub]

/-- The sets of energies of the competitors with boundary values `p · x` on `z + □` and on `□`
(for the shifted field) coincide: `u ↦ u(z + ·) - p · z` is a bijection of the competitors. -/
private lemma competitorEnergies_translate (c : Edge d → ℝ) (z : Site d) (L : ℕ)
    (p : Fin d → ℝ) :
    {E | ∃ u : Site d → ℝ, (∀ x ∈ vertexBoundary z L, u x = affine p x) ∧
        E = cubeEnergy c z L u} =
    {E | ∃ u : Site d → ℝ, (∀ x ∈ vertexBoundary 0 L, u x = affine p x) ∧
        E = cubeEnergy (shiftEdgeField z c) 0 L u} := by
  ext E
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨fun x => u (z + x) - affine p z, fun x hx => ?_, ?_⟩
    · have h := hu (z + x) ((add_mem_vertexBoundary_iff z x L).2 hx)
      show u (z + x) - affine p z = affine p x
      rw [h, affine_add]
      ring
    · have h := cubeEnergy_add_const (shiftEdgeField z c) 0 L
        (fun x => u (z + x) - affine p z) (affine p z)
      simp only [sub_add_cancel] at h
      rw [cubeEnergy_translate c z L u, h]
  · rintro ⟨u, hu, rfl⟩
    refine ⟨fun y => u (y - z) + affine p z, fun y hy => ?_, ?_⟩
    · have hy' : y - z ∈ vertexBoundary 0 L := by
        refine (add_mem_vertexBoundary_iff z (y - z) L).1 ?_
        simpa using hy
      have h := affine_add p z (y - z)
      rw [add_sub_cancel] at h
      show u (y - z) + affine p z = affine p y
      rw [hu _ hy']
      linarith
    · rw [cubeEnergy_translate c z L]
      have h : (fun x => (fun y => u (y - z) + affine p z) (z + x)) =
          fun x => u x + affine p z := by
        funext x
        simp
      rw [h, cubeEnergy_add_const]

/-- The sets of values `2 q · 𝒢_□(u) - ℰ_□(u)` over all competitors on `z + □` and on `□` (for the
shifted field) coincide: `u ↦ u(z + ·)` is a bijection of the competitors. -/
private lemma dualValues_translate (c : Edge d → ℝ) (z : Site d) (L : ℕ) (q : Fin d → ℝ) :
    {E | ∃ u : Site d → ℝ, E = 2 * (q ⬝ᵥ cubeMeanGrad z L u) - cubeEnergy c z L u} =
    {E | ∃ u : Site d → ℝ, E = 2 * (q ⬝ᵥ cubeMeanGrad 0 L u) -
        cubeEnergy (shiftEdgeField z c) 0 L u} := by
  ext E
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨fun x => u (z + x), by rw [cubeMeanGrad_translate z L u, cubeEnergy_translate c z L u]⟩
  · rintro ⟨u, rfl⟩
    refine ⟨fun y => u (y - z), ?_⟩
    rw [cubeMeanGrad_translate z L, cubeEnergy_translate c z L]
    have h : (fun x => (fun y => u (y - z)) (z + x)) = u := by
      funext x
      simp
    rw [h]

/-- **Translation covariance.** `A_{z+□}(c) = A_□(τ_z c)`, where `(τ_z c)_e = c_{z+e}`
(`shiftEdgeField`). Route: `u ↦ u(z + ·) - p·z` is a bijection between the competitors on
`z + □` with boundary values `p·x` and those on `□`, using that the face weights and the vertex
boundary are translation covariant and `affine p (z + x) = affine p x + affine p z`. This turns
stationarity of the law of `c` into stationarity of the law of `(A_□, B_□)`. -/
theorem coarseA_translate (c : Edge d → ℝ) (hc : ∀ e, 0 < c e) (z : Site d) (L : ℕ) :
    coarseA c z L (fun e _ => hc e) =
      coarseA (shiftEdgeField z c) 0 L (fun e _ => hc (z + e.1, e.2)) := by
  have h1 := coarseA_spec c z L (fun e _ => hc e)
  have h2 := coarseA_spec (shiftEdgeField z c) 0 L (fun e _ => hc (z + e.1, e.2))
  refine eq_of_dotProduct_eq_symm h1.1 h2.1 fun p => ?_
  refine (h1.2 p).unique ?_
  rw [competitorEnergies_translate c z L p]
  exact h2.2 p

/-- **Translation covariance.** `B_{z+□}(c) = B_□(τ_z c)`, where `(τ_z c)_e = c_{z+e}`
(`shiftEdgeField`). Route: `u ↦ u(z + ·)` is a bijection from the competitors on `z + □` to those
on `□` for `τ_z c` that preserves the value `2 q · 𝒢_□(u) - ℰ_□(u)`. -/
theorem coarseB_translate (c : Edge d → ℝ) (hc : ∀ e, 0 < c e) (z : Site d) (L : ℕ) :
    coarseB c z L (fun e _ => hc e) =
      coarseB (shiftEdgeField z c) 0 L (fun e _ => hc (z + e.1, e.2)) := by
  have h1 := coarseB_spec c z L (fun e _ => hc e)
  have h2 := coarseB_spec (shiftEdgeField z c) 0 L (fun e _ => hc (z + e.1, e.2))
  refine eq_of_dotProduct_eq_symm h1.1 h2.1 fun q => ?_
  refine (h1.2 q).unique ?_
  rw [dualValues_translate c z L q]
  exact h2.2 q

end LatticeHC

end
