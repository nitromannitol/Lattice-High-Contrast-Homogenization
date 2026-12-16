import LatticeHC.Support.AppendixA.CoarseDefs

/-!
# The Neumann maximizer and its Euler–Lagrange equation

For conductances positive on a lattice cube there is a maximizer `u_N` of `2q·𝒢_□(u) − ℰ_□(u)` with
`ℰ_□(u_N, v) = q·𝒢_□(v)` for every `v` (e:Neumann-Euler) and `ℰ_□(u_N) = q·B_□ q`: the first
variation along `u_N + t v` vanishes because a quadratic in `t` that is everywhere nonpositive has
zero linear coefficient.
-/

open LatticeProb Matrix

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- The mean gradient is affine along a direction: `q · 𝒢_□(u + t v) = q · 𝒢_□(u) +
t (q · 𝒢_□(v))`. -/
theorem dotProduct_cubeMeanGrad_add_smul (z : Site d) (L : ℕ) (q : Fin d → ℝ) (t : ℝ)
    (u v : Site d → ℝ) :
    q ⬝ᵥ cubeMeanGrad z L (fun x => u x + t * v x) =
      q ⬝ᵥ cubeMeanGrad z L u + t * (q ⬝ᵥ cubeMeanGrad z L v) := by
  simp only [dotProduct, cubeMeanGrad, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun e _ => ?_
  ring

/-- The expansion `ℰ_□(u + t v) = ℰ_□(u) + 2 t ℰ_□(u, v) + t² ℰ_□(v)`. -/
theorem cubeEnergy_add_smul_fun (c : Edge d → ℝ) (z : Site d) (L : ℕ) (t : ℝ)
    (u v : Site d → ℝ) :
    cubeEnergy c z L (fun x => u x + t * v x) =
      cubeEnergy c z L u + 2 * t * cubeBilin c z L u v + t ^ 2 * cubeEnergy c z L v := by
  simp only [cubeEnergy, cubeBilin, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  ring

/-- A real quadratic `t ↦ 2 t a - t² E` that is nonpositive for every `t` has `a = 0`: test with
`t = a / (|E| + 1)`, where it equals `a² (2 (|E| + 1) - E) / (|E| + 1)²`. -/
theorem eq_zero_of_forall_two_mul_sub_sq_mul_le_zero (a E : ℝ)
    (h : ∀ t : ℝ, 2 * t * a - t ^ 2 * E ≤ 0) : a = 0 := by
  by_contra ha
  have hm : 0 < |E| + 1 := by positivity
  have h1 := h (a / (|E| + 1))
  have h2 : 2 * (a / (|E| + 1)) * a - (a / (|E| + 1)) ^ 2 * E =
      a ^ 2 * (2 * (|E| + 1) - E) / (|E| + 1) ^ 2 := by
    field_simp
  have h3 : 0 < a ^ 2 * (2 * (|E| + 1) - E) / (|E| + 1) ^ 2 :=
    div_pos (mul_pos (by positivity) (by linarith [le_abs_self E, abs_nonneg E])) (by positivity)
  linarith

/-- **The Neumann maximizer and its Euler–Lagrange equation** (e:Neumann-Euler): for conductances
positive on the edges of `□`, there is `u_N` with `ℰ_□(u_N, v) = q·𝒢_□(v)` for every `v`, and
`ℰ_□(u_N) = q·B_□ q` (take a maximizer from `coarseB_spec`; the first variation along `u_N + t v`
vanishes; testing with `v = u_N` identifies the maximum). -/
theorem exists_neumann_maximizer (c : Edge d → ℝ) (z : Site d) (L : ℕ)
    (hc : ∀ e ∈ edgesOf z L, 0 < c e) (q : Fin d → ℝ) :
    ∃ u : Site d → ℝ, (∀ v : Site d → ℝ, cubeBilin c z L u v = q ⬝ᵥ cubeMeanGrad z L v) ∧
      cubeEnergy c z L u = q ⬝ᵥ (coarseB c z L hc *ᵥ q) := by
  obtain ⟨u, hu⟩ := ((coarseB_spec c z L hc).2 q).1
  have hEuler : ∀ v : Site d → ℝ, cubeBilin c z L u v = q ⬝ᵥ cubeMeanGrad z L v := by
    intro v
    have h : ∀ t : ℝ, 2 * t * (q ⬝ᵥ cubeMeanGrad z L v - cubeBilin c z L u v) -
        t ^ 2 * cubeEnergy c z L v ≤ 0 := by
      intro t
      have h1 := ((coarseB_spec c z L hc).2 q).2
        (⟨fun x => u x + t * v x, rfl⟩ : _ ∈ {E | ∃ w : Site d → ℝ,
          E = 2 * (q ⬝ᵥ cubeMeanGrad z L w) - cubeEnergy c z L w})
      rw [dotProduct_cubeMeanGrad_add_smul, cubeEnergy_add_smul_fun] at h1
      linarith
    have h0 := eq_zero_of_forall_two_mul_sub_sq_mul_le_zero _ _ h
    linarith
  refine ⟨u, hEuler, ?_⟩
  have h2 := hEuler u
  rw [cubeBilin_self] at h2
  rw [hu, h2]
  ring

end LatticeHC

end
