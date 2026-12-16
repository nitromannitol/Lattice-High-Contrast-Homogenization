import LatticeHC.Support.TwoScale.DiscreteSolution
import LatticeHC.Support.TwoScale.PrimalDual
import LatticeHC.Support.WeakNorm.BlockOscGrad
import LatticeHC.Support.WeakNorm.CutoffCube
import LatticeHC.Support.WeakNorm.Multiscale

/-!
# The duality gap bounds the bracket

Equation (e:primal-dual): for `φ` vanishing outside `openBox d L` and a flow `J` on the edges of the
cube with `L div J = g` there, the quadratic form `L^{−(d+2)} Σ g G g` equals
`2⟨g, φ⟩ − ℰ(φ) + E` with `E ≥ 0` the energy of `L^{−2} G g − φ`, and `E` is at most the
face-weighted duality gap of `(φ, J)` (Dirichlet and Thomson principles and summation by parts).
-/

open LatticeProb

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- A site of the open box `{1, …, L − 1}^d` lies in the lattice cube `{0, …, L}^d`. -/
theorem mem_latticeCube_of_mem_openBox {L : ℕ} {x : Site d} (hx : x ∈ openBox d L) :
    x ∈ latticeCube (0 : Site d) L :=
  ((mem_openBox_iff_mem_latticeCube_not_mem_vertexBoundary L x).1 hx).1

/-- A site `x` such that `x` or `x + e_j` lies in the open box lies in the lattice cube. -/
theorem mem_latticeCube_of_mem_openBox_or_add_unit_mem_openBox {L : ℕ} {x : Site d} (j : Fin d)
    (hx : x ∈ openBox d L ∨ x + unit j ∈ openBox d L) : x ∈ latticeCube (0 : Site d) L := by
  rcases hx with hx | hx
  · exact mem_latticeCube_of_mem_openBox hx
  · obtain ⟨h1, h2⟩ := (mem_openBox_iff_mem_latticeCube_not_mem_vertexBoundary L _).1 hx
    simpa using (unit_neighbours_mem_latticeCube h1 h2 j).2

/-- The face weight is positive. -/
theorem faceWeight_pos (z : Site d) (L : ℕ) (e : Edge d) : 0 < faceWeight z L e :=
  pow_pos (by norm_num) _

/-- For an edge function supported on the edges of the cube `z + {0, …, L}^d`, summing over the
sites `x` of the cube and the directions `j` is summing over the edges of the cube. -/
theorem sum_latticeCube_sum_eq_sum_edgesOf (z : Site d) (L : ℕ) (h : Edge d → ℝ)
    (h0 : ∀ e, e ∉ edgesOf z L → h e = 0) :
    ∑ x ∈ latticeCube z L, ∑ j : Fin d, h (x, j) = ∑ e ∈ edgesOf z L, h e := by
  classical
  rw [← Finset.sum_product' (f := fun x j => h (x, j))]
  exact (Finset.sum_subset (Finset.filter_subset _ _) fun e _ he => h0 e he).symm

/-- **The energy of `φ` on the cube**: for `φ` vanishing outside the open box, the face-weighted
average `cubeAvg` of `c |∇φ|²` is `L^{-d}` times the sum over the sites `x` of the cube and the
directions `j` of `c (x, j) (φ(x + e_j) − φ(x))²`. -/
theorem cubeAvg_sq_gradient_eq_sum_latticeCube (c : Edge d → ℝ) (L : ℕ) (φ : Site d → ℝ)
    (hφ : ∀ x, x ∉ openBox d L → φ x = 0) :
    cubeAvg 0 L (fun e => c e * (φ e.tgt - φ e.src) ^ 2) =
      ((L : ℝ) ^ d)⁻¹ * ∑ x ∈ latticeCube (0 : Site d) L, ∑ j : Fin d,
        c (x, j) * (φ (x + unit j) - φ x) ^ 2 := by
  have hψ : ∀ x, φ x ≠ 0 → ∀ i, 1 ≤ x i ∧ x i + 1 ≤ (L : ℤ) := by
    intro x hx i
    have hxU : x ∈ openBox d L := by
      by_contra h
      exact hx (hφ x h)
    have := Finset.mem_Ioo.1 ((Fintype.mem_piFinset.1 hxU) i)
    omega
  rw [cubeAvg, sum_edgesOf_faceWeight_mul_eq_sum_latticeCube hψ _
    (fun e h1 h2 => by simp [h1, h2])]
  rfl

/-- The unweighted sum of `J²/c` over the edges of the cube is at most the face-weighted sum
`J²/(w c)`, since `0 < w ≤ 1`. -/
theorem sum_edgesOf_sq_div_le_sum_sq_div_faceWeight_mul (c : Edge d → ℝ) (hc : ∀ e, 0 < c e)
    (z : Site d) (L : ℕ) (J : Edge d → ℝ) :
    ∑ e ∈ edgesOf z L, J e ^ 2 / c e ≤ ∑ e ∈ edgesOf z L, J e ^ 2 / (faceWeight z L e * c e) := by
  refine Finset.sum_le_sum fun e _ => ?_
  have hw := faceWeight_pos z L e
  have hw1 := faceWeight_le_one z L e
  have hce := hc e
  exact div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hw hce) (by nlinarith)

/-- **Summation by parts against the flow**: for a flow `J` supported on the edges of the cube with
`L ∇*J = g` on the open box and `φ` vanishing outside the open box,
`Σ_{e ⊂ cube} J_e ∇φ(e) = L⁻¹ Σ_U g φ`. -/
theorem sum_edgesOf_flow_mul_gradient_eq (L : ℕ) (hL : 1 ≤ L) (g φ : Site d → ℝ)
    (J : Edge d → ℝ) (hφ : ∀ x, x ∉ openBox d L → φ x = 0)
    (hJ0 : ∀ e, e ∉ edgesOf (0 : Site d) L → J e = 0)
    (hJ : ∀ x ∈ openBox d L, (L : ℝ) * ∑ j, (J (x - unit j, j) - J (x, j)) = g x) :
    ∑ e ∈ edgesOf (0 : Site d) L, J e * (φ e.tgt - φ e.src) =
      ((L : ℝ))⁻¹ * ∑ x ∈ openBox d L, g x * φ x := by
  have hL0 : (L : ℝ) ≠ 0 := by
    have : (0 : ℝ) < L := by exact_mod_cast hL
    exact this.ne'
  rw [← sum_latticeCube_sum_eq_sum_edgesOf 0 L (fun e => J e * (φ e.tgt - φ e.src))
    (fun e he => by simp [hJ0 e he])]
  have h2 := sum_mul_divergence_eq_sum_gradient J (openBox d L) (latticeCube (0 : Site d) L) φ hφ
    (fun x j hx => mem_latticeCube_of_mem_openBox_or_add_unit_mem_openBox j hx)
  refine Eq.trans h2.symm ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hD : ∑ j, (J (x - unit j, j) - J (x, j)) = ((L : ℝ))⁻¹ * g x := by
    rw [← hJ x hx]
    field_simp
  rw [hD]
  ring

/-- **The gap expansion**: `Σ_e (L w c ∇φ − J)²/(w c) = L² Σ_e w c (∇φ)² − 2L Σ_e J ∇φ +
Σ_e J²/(w c)`. -/
theorem sum_edgesOf_gap_expansion (c : Edge d → ℝ) (hc : ∀ e, 0 < c e) (L : ℕ)
    (φ : Site d → ℝ) (J : Edge d → ℝ) :
    ∑ e ∈ edgesOf (0 : Site d) L,
        ((L : ℝ) * faceWeight 0 L e * c e * (φ e.tgt - φ e.src) - J e) ^ 2 /
          (faceWeight 0 L e * c e) =
      (L : ℝ) ^ 2 * ∑ e ∈ edgesOf (0 : Site d) L,
          faceWeight 0 L e * (c e * (φ e.tgt - φ e.src) ^ 2) -
        2 * (L : ℝ) * ∑ e ∈ edgesOf (0 : Site d) L, J e * (φ e.tgt - φ e.src) +
      ∑ e ∈ edgesOf (0 : Site d) L, J e ^ 2 / (faceWeight 0 L e * c e) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hw := faceWeight_pos 0 L e
  have hce := hc e
  field_simp
  ring

/-- **The scaled Dirichlet identity**: the quadratic form `L^{−(d+2)} Σ g G g` equals
`2 L^{−d} Σ_U g φ − L² L^{−d} ℰ(φ) + L² L^{−d} ℰ(L^{−2} G g − φ)`, with energies summed over the
sites of the cube (the unscaled identity `sum_mul_dirichletGreen_eq_primal` with `ψ = L² φ`). -/
theorem scaled_quadratic_form_eq_primal (hd : 1 ≤ d) (c : Edge d → ℝ) (hc : ∀ e, 0 < c e)
    (L : ℕ) (hL : 1 ≤ L) (g φ : Site d → ℝ) (hφ : ∀ x, x ∉ openBox d L → φ x = 0) :
    ((L : ℝ) ^ (d + 2))⁻¹ * ∑ x ∈ openBox d L,
        g x * ∑ z ∈ openBox d L, dirichletGreen c (openBox d L) x z * g z =
      2 * (((L : ℝ) ^ d)⁻¹ * ∑ x ∈ openBox d L, g x * φ x) -
        (L : ℝ) ^ 2 * (((L : ℝ) ^ d)⁻¹ * ∑ x ∈ latticeCube (0 : Site d) L, ∑ j : Fin d,
          c (x, j) * (φ (x + unit j) - φ x) ^ 2) +
        (L : ℝ) ^ 2 * (((L : ℝ) ^ d)⁻¹ * ∑ x ∈ latticeCube (0 : Site d) L, ∑ j : Fin d,
          c (x, j) * ((((L : ℝ) ^ 2)⁻¹ * ∑ z ∈ openBox d L,
              dirichletGreen c (openBox d L) (x + unit j) z * g z - φ (x + unit j)) -
            (((L : ℝ) ^ 2)⁻¹ * ∑ z ∈ openBox d L,
              dirichletGreen c (openBox d L) x z * g z - φ x)) ^ 2) := by
  have hL0 : (L : ℝ) ≠ 0 := by
    have : (0 : ℝ) < L := by exact_mod_cast hL
    exact this.ne'
  have hprim := sum_mul_dirichletGreen_eq_primal hd c hc (openBox d L)
    (latticeCube (0 : Site d) L) g (fun x => (L : ℝ) ^ 2 * φ x)
    (fun x hx => by simp [hφ x hx])
    (fun x j hx => mem_latticeCube_of_mem_openBox_or_add_unit_mem_openBox j hx)
  beta_reduce at hprim
  have e1 : ∑ x ∈ openBox d L, g x * ((L : ℝ) ^ 2 * φ x) =
      (L : ℝ) ^ 2 * ∑ x ∈ openBox d L, g x * φ x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  have e2 : ∑ x ∈ latticeCube (0 : Site d) L, ∑ j : Fin d,
      c (x, j) * ((L : ℝ) ^ 2 * φ (x + unit j) - (L : ℝ) ^ 2 * φ x) ^ 2 =
      (L : ℝ) ^ 4 * ∑ x ∈ latticeCube (0 : Site d) L, ∑ j : Fin d,
        c (x, j) * (φ (x + unit j) - φ x) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e3 : ∑ x ∈ latticeCube (0 : Site d) L, ∑ j : Fin d,
      c (x, j) * (((∑ z ∈ openBox d L, dirichletGreen c (openBox d L) (x + unit j) z * g z) -
          (L : ℝ) ^ 2 * φ (x + unit j)) -
        ((∑ z ∈ openBox d L, dirichletGreen c (openBox d L) x z * g z) -
          (L : ℝ) ^ 2 * φ x)) ^ 2 =
      (L : ℝ) ^ 4 * ∑ x ∈ latticeCube (0 : Site d) L, ∑ j : Fin d,
        c (x, j) * ((((L : ℝ) ^ 2)⁻¹ * ∑ z ∈ openBox d L,
              dirichletGreen c (openBox d L) (x + unit j) z * g z - φ (x + unit j)) -
            (((L : ℝ) ^ 2)⁻¹ * ∑ z ∈ openBox d L,
              dirichletGreen c (openBox d L) x z * g z - φ x)) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  have key : ∀ a b c' : ℝ, ((L : ℝ) ^ (d + 2))⁻¹ * (2 * ((L : ℝ) ^ 2 * a) - (L : ℝ) ^ 4 * b +
      (L : ℝ) ^ 4 * c') = 2 * (((L : ℝ) ^ d)⁻¹ * a) - (L : ℝ) ^ 2 * (((L : ℝ) ^ d)⁻¹ * b) +
      (L : ℝ) ^ 2 * (((L : ℝ) ^ d)⁻¹ * c') := by
    intro a b c'
    rw [pow_add]
    field_simp
  rw [hprim, e1, e2, e3]
  exact key _ _ _

/-- **Thomson's principle, scaled**: for a flow `J` with `L ∇*J = g` on the open box,
`L^{−(d+2)} Σ g G g ≤ L^{−d} Σ_{x ∈ cube} Σ_j J(x,j)²/c(x,j)` (the unscaled principle for the
flow `L J`). -/
theorem scaled_quadratic_form_le_flow_energy (hd : 1 ≤ d) (c : Edge d → ℝ) (hc : ∀ e, 0 < c e)
    (L : ℕ) (hL : 1 ≤ L) (g : Site d → ℝ) (J : Edge d → ℝ)
    (hJ : ∀ x ∈ openBox d L, (L : ℝ) * ∑ j, (J (x - unit j, j) - J (x, j)) = g x) :
    ((L : ℝ) ^ (d + 2))⁻¹ * ∑ x ∈ openBox d L,
        g x * ∑ z ∈ openBox d L, dirichletGreen c (openBox d L) x z * g z ≤
      ((L : ℝ) ^ d)⁻¹ * ∑ x ∈ latticeCube (0 : Site d) L, ∑ j : Fin d,
        J (x, j) ^ 2 / c (x, j) := by
  have hL0 : (L : ℝ) ≠ 0 := by
    have : (0 : ℝ) < L := by exact_mod_cast hL
    exact this.ne'
  have hthom := sum_mul_dirichletGreen_le_thomson hd c hc (openBox d L)
    (latticeCube (0 : Site d) L) g (fun e => (L : ℝ) * J e)
    (fun x hx => by
      rw [← hJ x hx, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring)
    (fun x j hx => mem_latticeCube_of_mem_openBox_or_add_unit_mem_openBox j hx)
  have e1 : ∑ x ∈ latticeCube (0 : Site d) L, ∑ j : Fin d,
      ((L : ℝ) * J (x, j)) ^ 2 / c (x, j) =
      (L : ℝ) ^ 2 * ∑ x ∈ latticeCube (0 : Site d) L, ∑ j : Fin d, J (x, j) ^ 2 / c (x, j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hd2 : ((L : ℝ) ^ (d + 2))⁻¹ * (L : ℝ) ^ 2 = ((L : ℝ) ^ d)⁻¹ := by
    rw [pow_add]
    field_simp
  calc ((L : ℝ) ^ (d + 2))⁻¹ * ∑ x ∈ openBox d L,
        g x * ∑ z ∈ openBox d L, dirichletGreen c (openBox d L) x z * g z
      ≤ ((L : ℝ) ^ (d + 2))⁻¹ * (∑ x ∈ latticeCube (0 : Site d) L, ∑ j : Fin d,
          ((L : ℝ) * J (x, j)) ^ 2 / c (x, j)) :=
        mul_le_mul_of_nonneg_left hthom (by positivity)
    _ = ((L : ℝ) ^ d)⁻¹ * ∑ x ∈ latticeCube (0 : Site d) L, ∑ j : Fin d,
        J (x, j) ^ 2 / c (x, j) := by
        rw [e1, ← mul_assoc, hd2]

/-- **The duality gap bounds the bracket** (e:primal-dual): with `U = openBox d L`, a source `g`,
`φ` vanishing outside `U` and a flow `J` supported on the edges of `{0, …, L}^d` with
`L Σ_j (J(x − e_j, j) − J(x, j)) = g x` on `U`, the quadratic form
`𝒬 = L^{−(d+2)} Σ_{x,z ∈ U} g_x G_U(x, z) g_z` equals `2⟨g, φ⟩ − ℰ(φ) + E`, where
`⟨g, φ⟩ = L^{−d} Σ_U g φ`, `ℰ(φ) = L² cubeAvg(c |∇φ|²)` and `E ≥ 0` is the energy
`L^{2−d} Σ_{x ∈ cube} Σ_j c |∇(u − φ)|²` of `u − φ`, `u = L^{−2} G_U g`; and `E` is at most the
duality gap `L^{−d} Σ_{e ⊂ cube} (L w_e c_e ∇φ(e) − J_e)² / (w_e c_e)` (Dirichlet and Thomson
principles, `w ≤ 1`, summation by parts against `J`). -/
theorem eq_primal_and_energy_le_gap (hd : 1 ≤ d) (c : Edge d → ℝ) (hc : ∀ e, 0 < c e) (L : ℕ)
    (hL : 1 ≤ L) (g φ : Site d → ℝ) (J : Edge d → ℝ)
    (hφ : ∀ x, x ∉ openBox d L → φ x = 0)
    (hJ0 : ∀ e, e ∉ edgesOf (0 : Site d) L → J e = 0)
    (hJ : ∀ x ∈ openBox d L, (L : ℝ) * ∑ j, (J (x - unit j, j) - J (x, j)) = g x) :
    ((L : ℝ) ^ (d + 2))⁻¹ * ∑ x ∈ openBox d L,
        g x * ∑ z ∈ openBox d L, dirichletGreen c (openBox d L) x z * g z =
      2 * (((L : ℝ) ^ d)⁻¹ * ∑ x ∈ openBox d L, g x * φ x) -
        (L : ℝ) ^ 2 * cubeAvg 0 L (fun e => c e * (φ e.tgt - φ e.src) ^ 2) +
        (L : ℝ) ^ 2 * (((L : ℝ) ^ d)⁻¹ * ∑ x ∈ latticeCube (0 : Site d) L, ∑ j : Fin d,
          c (x, j) * ((((L : ℝ) ^ 2)⁻¹ * ∑ z ∈ openBox d L,
              dirichletGreen c (openBox d L) (x + unit j) z * g z - φ (x + unit j)) -
            (((L : ℝ) ^ 2)⁻¹ * ∑ z ∈ openBox d L,
              dirichletGreen c (openBox d L) x z * g z - φ x)) ^ 2) ∧
      (L : ℝ) ^ 2 * (((L : ℝ) ^ d)⁻¹ * ∑ x ∈ latticeCube (0 : Site d) L, ∑ j : Fin d,
          c (x, j) * ((((L : ℝ) ^ 2)⁻¹ * ∑ z ∈ openBox d L,
              dirichletGreen c (openBox d L) (x + unit j) z * g z - φ (x + unit j)) -
            (((L : ℝ) ^ 2)⁻¹ * ∑ z ∈ openBox d L,
              dirichletGreen c (openBox d L) x z * g z - φ x)) ^ 2) ≤
        ((L : ℝ) ^ d)⁻¹ * ∑ e ∈ edgesOf (0 : Site d) L,
          ((L : ℝ) * faceWeight 0 L e * c e * (φ e.tgt - φ e.src) - J e) ^ 2 /
            (faceWeight 0 L e * c e) := by
  have hL0 : (L : ℝ) ≠ 0 := by
    have : (0 : ℝ) < L := by exact_mod_cast hL
    exact this.ne'
  have hprim := scaled_quadratic_form_eq_primal hd c hc L hL g φ hφ
  have hcube := cubeAvg_sq_gradient_eq_sum_latticeCube c L φ hφ
  have hthom := scaled_quadratic_form_le_flow_energy hd c hc L hL g J hJ
  have hflowS := sum_latticeCube_sum_eq_sum_edgesOf (0 : Site d) L (fun e => J e ^ 2 / c e)
    (fun e he => by simp [hJ0 e he])
  have hcmp := sum_edgesOf_sq_div_le_sum_sq_div_faceWeight_mul c hc (0 : Site d) L J
  have hgrad := sum_edgesOf_flow_mul_gradient_eq L hL g φ J hφ hJ0 hJ
  have hexp := sum_edgesOf_gap_expansion c hc L φ J
  have hgap : ((L : ℝ) ^ d)⁻¹ * ∑ e ∈ edgesOf (0 : Site d) L,
        ((L : ℝ) * faceWeight 0 L e * c e * (φ e.tgt - φ e.src) - J e) ^ 2 /
          (faceWeight 0 L e * c e) =
      (L : ℝ) ^ 2 * cubeAvg 0 L (fun e => c e * (φ e.tgt - φ e.src) ^ 2) -
        2 * (((L : ℝ) ^ d)⁻¹ * ∑ x ∈ openBox d L, g x * φ x) +
        ((L : ℝ) ^ d)⁻¹ * ∑ e ∈ edgesOf (0 : Site d) L,
          J e ^ 2 / (faceWeight 0 L e * c e) := by
    rw [hexp, hgrad, cubeAvg]
    field_simp
  have hT : ((L : ℝ) ^ d)⁻¹ * ∑ x ∈ latticeCube (0 : Site d) L, ∑ j : Fin d,
        J (x, j) ^ 2 / c (x, j) ≤
      ((L : ℝ) ^ d)⁻¹ * ∑ e ∈ edgesOf (0 : Site d) L,
        J e ^ 2 / (faceWeight 0 L e * c e) := by
    rw [hflowS]
    exact mul_le_mul_of_nonneg_left hcmp (by positivity)
  rw [← hcube] at hprim
  refine ⟨hprim, ?_⟩
  rw [hgap]
  linarith

end LatticeHC

end
