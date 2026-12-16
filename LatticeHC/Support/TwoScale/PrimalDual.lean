import LatticeHC.Support.TwoScale.DirichletProblem

/-!
# The primal and dual principles on a finite set

The equality and inequality of (e:primal-dual) on a finite set `U`, unscaled: the quadratic form of
the Dirichlet Green function is the energy of the solution; for every `φ` vanishing off `U`, `Σ g u
= 2 Σ g φ − ℰ(φ) + ℰ(u − φ)`; and for every flow `J` with divergence `g` on `U`, Thomson's principle
`Σ g u ≤ Σ_e J_e²/c_e`.
-/

open LatticeProb

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- The solution `g_U g` of the Dirichlet problem vanishes off `U`. -/
theorem sum_dirichletGreen_mul_eq_zero_of_not_mem (c : Edge d → ℝ) (U : Finset (Site d))
    (g : Site d → ℝ) {y : Site d} (hy : y ∉ U) :
    ∑ z ∈ U, dirichletGreen c U y z * g z = 0 := by
  simp [dirichletGreen, hy]

/-- The quadratic form `Σ_{x,z∈U} g_x g_U(x,z) g_z` is `Σ_{x∈U} g_x u_x` for `u = g_U g`. -/
theorem sum_mul_dirichletGreen_mul_eq_sum_mul (c : Edge d → ℝ) (U : Finset (Site d))
    (g : Site d → ℝ) :
    ∑ x ∈ U, ∑ z ∈ U, g x * dirichletGreen c U x z * g z =
      ∑ x ∈ U, g x * (∑ z ∈ U, dirichletGreen c U x z * g z) := by
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => by ring

/-- For `u = g_U g`, `Σ_{x∈U} g_x u_x = Σ_{x∈S} Σ_j c(x,j)(∇_j u(x))²`. -/
theorem sum_mul_dirichletGreen_eq_energy_of_solution (hd : 1 ≤ d) (c : Edge d → ℝ)
    (hc : ∀ e, 0 < c e) (U S : Finset (Site d)) (g : Site d → ℝ)
    (hS : ∀ x (j : Fin d), (x ∈ U ∨ x + unit j ∈ U) → x ∈ S) :
    ∑ x ∈ U, g x * (∑ z ∈ U, dirichletGreen c U x z * g z) =
      ∑ x ∈ S, ∑ j : Fin d, c (x, j) *
        ((∑ z ∈ U, dirichletGreen c U (x + unit j) z * g z) -
          ∑ z ∈ U, dirichletGreen c U x z * g z) ^ 2 := by
  have hu : ∀ x, x ∉ U → (fun y => ∑ z ∈ U, dirichletGreen c U y z * g z) x = 0 :=
    fun x hx => sum_dirichletGreen_mul_eq_zero_of_not_mem c U g hx
  rw [← sum_mul_condLaplacian_eq c U S _ hu hS]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [condLaplacian_dirichletGreen hd c hc U g x hx]
  ring

/-- Expansion of the energy of a difference: with `a = ∇u` and `b = ∇φ`,
`Σ c (a − b)² = Σ c a² − 2 Σ c b a + Σ c b²`. -/
theorem sum_gradient_sub_sq_eq (c : Edge d → ℝ) (S : Finset (Site d)) (u φ : Site d → ℝ) :
    ∑ x ∈ S, ∑ j : Fin d, c (x, j) *
        ((u (x + unit j) - φ (x + unit j)) - (u x - φ x)) ^ 2 =
      ∑ x ∈ S, ∑ j : Fin d, c (x, j) * (u (x + unit j) - u x) ^ 2 -
        2 * ∑ x ∈ S, ∑ j : Fin d, c (x, j) *
          ((φ (x + unit j) - φ x) * (u (x + unit j) - u x)) +
      ∑ x ∈ S, ∑ j : Fin d, c (x, j) * (φ (x + unit j) - φ x) ^ 2 := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **The quadratic form of the Dirichlet Green function is the energy of the solution**:
with `u = g_U g`, `Σ_{x,z∈U} g_x g_U(x,z) g_z = Σ_{x∈S} Σ_j c(x,j)(∇_j u(x))²`. -/
theorem sum_mul_dirichletGreen_mul_eq_energy (hd : 1 ≤ d) (c : Edge d → ℝ) (hc : ∀ e, 0 < c e)
    (U S : Finset (Site d)) (g : Site d → ℝ)
    (hS : ∀ x (j : Fin d), (x ∈ U ∨ x + unit j ∈ U) → x ∈ S) :
    ∑ x ∈ U, ∑ z ∈ U, g x * dirichletGreen c U x z * g z =
      ∑ x ∈ S, ∑ j : Fin d, c (x, j) *
        ((∑ z ∈ U, dirichletGreen c U (x + unit j) z * g z) -
          ∑ z ∈ U, dirichletGreen c U x z * g z) ^ 2 := by
  rw [sum_mul_dirichletGreen_mul_eq_sum_mul]
  exact sum_mul_dirichletGreen_eq_energy_of_solution hd c hc U S g hS

/-- **The Dirichlet identity** (the equality in (e:primal-dual)): for `u = g_U g` and every `φ`
vanishing off `U`, `Σ_{x∈U} g_x u_x = 2 Σ_{x∈U} g_x φ_x − ℰ(φ) + ℰ(u − φ)`, with
`ℰ(v) = Σ_{x∈S} Σ_j c(x,j)(∇_j v(x))²`. -/
theorem sum_mul_dirichletGreen_eq_primal (hd : 1 ≤ d) (c : Edge d → ℝ) (hc : ∀ e, 0 < c e)
    (U S : Finset (Site d)) (g φ : Site d → ℝ) (hφ : ∀ x, x ∉ U → φ x = 0)
    (hS : ∀ x (j : Fin d), (x ∈ U ∨ x + unit j ∈ U) → x ∈ S) :
    ∑ x ∈ U, g x * (∑ z ∈ U, dirichletGreen c U x z * g z) =
      2 * ∑ x ∈ U, g x * φ x - ∑ x ∈ S, ∑ j : Fin d, c (x, j) * (φ (x + unit j) - φ x) ^ 2 +
        ∑ x ∈ S, ∑ j : Fin d, c (x, j) *
          (((∑ z ∈ U, dirichletGreen c U (x + unit j) z * g z) - φ (x + unit j)) -
            ((∑ z ∈ U, dirichletGreen c U x z * g z) - φ x)) ^ 2 := by
  have hE := sum_mul_dirichletGreen_eq_energy_of_solution hd c hc U S g hS
  have hbil := sum_mul_condLaplacian_eq_sum_gradient_mul c U S φ
    (fun y => ∑ z ∈ U, dirichletGreen c U y z * g z) hφ hS
  have hg : ∑ x ∈ U, φ x * condLaplacian c
      (fun y => ∑ z ∈ U, dirichletGreen c U y z * g z) x = ∑ x ∈ U, g x * φ x := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [condLaplacian_dirichletGreen hd c hc U g x hx]
    ring
  rw [hg] at hbil
  have hexp := sum_gradient_sub_sq_eq c S
    (fun y => ∑ z ∈ U, dirichletGreen c U y z * g z) φ
  beta_reduce at hbil hexp
  rw [hexp, ← hbil, ← hE]
  ring

/-- **Thomson's principle** (the inequality in (e:primal-dual), (e:Thomson)): for `u = g_U g` and
every flow `J` whose divergence `∇*J(x) = Σ_j (J(x − e_j, j) − J(x, j))` equals `g` on `U`,
`Σ_{x∈U} g_x u_x ≤ Σ_{x∈S} Σ_j J(x,j)²/c(x,j)`. -/
theorem sum_mul_dirichletGreen_le_thomson (hd : 1 ≤ d) (c : Edge d → ℝ) (hc : ∀ e, 0 < c e)
    (U S : Finset (Site d)) (g : Site d → ℝ) (J : Edge d → ℝ)
    (hJ : ∀ x ∈ U, ∑ j : Fin d, (J (x - unit j, j) - J (x, j)) = g x)
    (hS : ∀ x (j : Fin d), (x ∈ U ∨ x + unit j ∈ U) → x ∈ S) :
    ∑ x ∈ U, g x * (∑ z ∈ U, dirichletGreen c U x z * g z) ≤
      ∑ x ∈ S, ∑ j : Fin d, J (x, j) ^ 2 / c (x, j) := by
  have hE := sum_mul_dirichletGreen_eq_energy_of_solution hd c hc U S g hS
  have hu : ∀ x, x ∉ U → (fun y => ∑ z ∈ U, dirichletGreen c U y z * g z) x = 0 :=
    fun x hx => sum_dirichletGreen_mul_eq_zero_of_not_mem c U g hx
  have hflow := sum_mul_divergence_eq_sum_gradient J U S
    (fun y => ∑ z ∈ U, dirichletGreen c U y z * g z) hu hS
  have hg : ∑ x ∈ U, (∑ z ∈ U, dirichletGreen c U x z * g z) *
      ∑ j : Fin d, (J (x - unit j, j) - J (x, j)) =
      ∑ x ∈ U, g x * (∑ z ∈ U, dirichletGreen c U x z * g z) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [hJ x hx]
    ring
  beta_reduce at hflow
  rw [hg] at hflow
  have hpt : ∀ x : Site d, ∀ j : Fin d,
      2 * (J (x, j) * ((∑ z ∈ U, dirichletGreen c U (x + unit j) z * g z) -
          ∑ z ∈ U, dirichletGreen c U x z * g z)) -
        c (x, j) * ((∑ z ∈ U, dirichletGreen c U (x + unit j) z * g z) -
          ∑ z ∈ U, dirichletGreen c U x z * g z) ^ 2 ≤ J (x, j) ^ 2 / c (x, j) := by
    intro x j
    have hcx := hc (x, j)
    set a := (∑ z ∈ U, dirichletGreen c U (x + unit j) z * g z) -
      ∑ z ∈ U, dirichletGreen c U x z * g z
    have : J (x, j) ^ 2 / c (x, j) - (2 * (J (x, j) * a) - c (x, j) * a ^ 2) =
        c (x, j) * (J (x, j) / c (x, j) - a) ^ 2 := by
      field_simp
      ring
    nlinarith [mul_nonneg hcx.le (sq_nonneg (J (x, j) / c (x, j) - a))]
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ S) =>
    Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hpt x j
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  linarith

end LatticeHC

end
