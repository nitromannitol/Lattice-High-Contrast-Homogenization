import LatticeHC.Support.AppendixA.OptimizerPair
import LatticeHC.Support.TwoScale.DiscreteSolution

/-!
# The trial function and the trial flow

Step 2 of the proof of `e:general-dirichlet` and
`e:general-bracket`: the tiles `r y + {0, …, r}^d` of `{0, …, L}^d`, their slopes `ξ_y`, the trial
function `φ = ū + Σ_y (u_D(□_y, ξ_y) − ξ_y·x)` and the trial
flow `J = L w D ∇ū + L Σ_y w_y (c ∇u_N(□_y, D ξ_y) − D ξ_y) + I`. The trial function vanishes
outside `openBox d L`, the flow is supported on the edges of the cube, and `L div J = F + G` in
`openBox d L` when `L² D Δ_{lat} ū = F` and `L div I = G` (the tile fluxes are divergence free by
the Neumann Euler–Lagrange equation).
-/

open LatticeProb

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- The indices `y ∈ {0, …, ⌊L/r⌋ − 1}^d` of the tiles `r y + {0, …, r}^d` of `{0, …, L}^d`. -/
def tileIndex (d L r : ℕ) : Finset (Fin d → ℕ) := Fintype.piFinset fun _ => Finset.range (L / r)

/-- The corner `r y` of the tile with index `y`. -/
def tileCorner (r : ℕ) (y : Fin d → ℕ) : Site d := fun i => ((r * y i : ℕ) : ℤ)

/-- The slope `ξ_y` of the tile `y`: the discrete gradient of `ū` at its corner. -/
def tileSlope (ū : Site d → ℝ) (r : ℕ) (y : Fin d → ℕ) : Fin d → ℝ :=
  fun j => ū (tileCorner r y + unit j) - ū (tileCorner r y)

/-- The trial function `φ = ū + Σ_y (u_D(□_y, ξ_y) − ξ_y·x)`, each tile term extended by zero
(Step 2 of the proof of `e:general-dirichlet` and `e:general-bracket`). -/
def trialFunction (L r : ℕ) (ū : Site d → ℝ) (uD : (Fin d → ℕ) → Site d → ℝ) (x : Site d) : ℝ :=
  ū x + ∑ y ∈ tileIndex d L r,
    if x ∈ latticeCube (tileCorner r y) r then uD y x - affine (tileSlope ū r y) x else 0

/-- The trial flow `J = L w D ∇ū + L Σ_y w_y (c ∇u_N(□_y, D ξ_y) − D ξ_y) + I` on the edges of
`{0, …, L}^d` (Step 2 of the proof of `e:general-dirichlet` and `e:general-bracket`). -/
def trialFlow (c : Edge d → ℝ) (D : ℝ) (L r : ℕ) (ū : Site d → ℝ)
    (uN : (Fin d → ℕ) → Site d → ℝ) (I : Edge d → ℝ) (e : Edge d) : ℝ :=
  (if e ∈ edgesOf (0 : Site d) L then (L : ℝ) * faceWeight 0 L e * D * (ū e.tgt - ū e.src)
    else 0) +
    (L : ℝ) * ∑ y ∈ tileIndex d L r,
      (if e ∈ edgesOf (tileCorner r y) r then faceWeight (tileCorner r y) r e *
        (c e * (uN y e.tgt - uN y e.src) - D * tileSlope ū r y e.2) else 0) +
    I e

/-- A tile of `{0, …, L}^d` lies in the cube. -/
theorem latticeCube_tile_subset {L r : ℕ} {y : Fin d → ℕ} (hy : y ∈ tileIndex d L r) :
    latticeCube (tileCorner r y) r ⊆ latticeCube (0 : Site d) L := by
  intro x hx
  rw [mem_latticeCube_iff_coord] at hx ⊢
  intro i
  have hyi : y i < L / r := Finset.mem_range.1 (Fintype.mem_piFinset.1 hy i)
  have h1 : r * (y i + 1) ≤ L := (Nat.mul_le_mul_left r hyi).trans (Nat.mul_div_le L r)
  have h2 : (r : ℤ) * (y i + 1) ≤ L := by exact_mod_cast h1
  obtain ⟨a, b⟩ := hx i
  simp only [tileCorner, Pi.zero_apply] at a b ⊢
  push_cast at a b
  constructor <;> nlinarith [Nat.zero_le (r * y i)]

/-- The edges of a tile of `{0, …, L}^d` are edges of the cube. -/
theorem edgesOf_tile_subset {L r : ℕ} {y : Fin d → ℕ} (hy : y ∈ tileIndex d L r) :
    edgesOf (tileCorner r y) r ⊆ edgesOf (0 : Site d) L := by
  intro e he
  simp only [edgesOf, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at he ⊢
  exact ⟨latticeCube_tile_subset hy he.1, latticeCube_tile_subset hy he.2⟩

/-- The trial function vanishes outside `openBox d L`: each tile term vanishes at a vertex of the
cube off the open box, which lies on the vertex boundary of the tile, where `u_D` is affine. -/
theorem trialFunction_eq_zero_of_not_mem_openBox (L r : ℕ) (c : Edge d → ℝ)
    (hc : ∀ e, 0 < c e) (D : ℝ) (ū : Site d → ℝ) (uN uD : (Fin d → ℕ) → Site d → ℝ)
    (hpair : ∀ y, IsOptimizerPair c (tileCorner r y) r (fun e _ => hc e) (tileSlope ū r y)
      (D • tileSlope ū r y) (uN y) (uD y))
    (hū0 : ∀ x, x ∉ openBox d L → ū x = 0) {x : Site d} (hx : x ∉ openBox d L) :
    trialFunction L r ū uD x = 0 := by
  unfold trialFunction
  rw [hū0 x hx, zero_add]
  refine Finset.sum_eq_zero fun y hy => ?_
  split_ifs with hxy
  · have hxb : x ∈ vertexBoundary (0 : Site d) L := by
      by_contra hb
      exact hx ((mem_openBox_iff_mem_latticeCube_not_mem_vertexBoundary L x).2
        ⟨latticeCube_tile_subset hy hxy, hb⟩)
    rw [(hpair y).2.2.1 x (mem_vertexBoundary_of_mem_subcube (latticeCube_tile_subset hy) hxy hxb),
      sub_self]
  · rfl

/-- The trial flow is supported on the edges of the cube. -/
theorem trialFlow_eq_zero_of_not_mem_edgesOf (c : Edge d → ℝ) (D : ℝ) (L r : ℕ)
    (ū : Site d → ℝ) (uN : (Fin d → ℕ) → Site d → ℝ) (I : Edge d → ℝ)
    (hI0 : ∀ e, e ∉ edgesOf (0 : Site d) L → I e = 0) {e : Edge d}
    (he : e ∉ edgesOf (0 : Site d) L) : trialFlow c D L r ū uN I e = 0 := by
  unfold trialFlow
  rw [if_neg he, hI0 e he, add_zero, zero_add]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun y hy => ?_)
  exact if_neg fun h => he (edgesOf_tile_subset hy h)

/-- A sum over edges `e ∈ s` selected by a predicate `P` whose edges `(y, j)` are exactly those
with base point `y = a j` is a sum over the `d` edges `(a j, j)`, the terms of those outside `s`
being zero. -/
theorem sum_ite_edge_eq_sum_fin (s : Finset (Edge d)) (P : Edge d → Prop)
    [DecidablePred P] (a : Fin d → Site d) (hP : ∀ (y : Site d) (j : Fin d), P (y, j) ↔ y = a j)
    (G : Edge d → ℝ) :
    ∑ e ∈ s, (if P e then G e else 0) = ∑ j, if (a j, j) ∈ s then G (a j, j) else 0 := by
  classical
  conv_lhs => rw [← Finset.sum_filter]
  conv_rhs => rw [← Finset.sum_filter]
  refine Finset.sum_nbij' Prod.snd (fun j => (a j, j)) ?_ ?_ ?_ ?_ ?_
  · intro e he
    obtain ⟨y, j⟩ := e
    have hy : y = a j := (hP y j).1 (Finset.mem_filter.1 he).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rw [← hy]
    exact (Finset.mem_filter.1 he).1
  · intro j hj
    exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hj).2, (hP _ j).2 rfl⟩
  · intro e he
    obtain ⟨y, j⟩ := e
    have hy : y = a j := (hP y j).1 (Finset.mem_filter.1 he).2
    simp [hy]
  · intro j _
    rfl
  · intro e he
    obtain ⟨y, j⟩ := e
    have hy : y = a j := (hP y j).1 (Finset.mem_filter.1 he).2
    simp [hy]

/-- The sum over the edges of the cube ending at a vertex `x` is a sum over the `d` edges
`(x - e_j, j)`, the terms of those outside the cube being zero. -/
theorem sum_edgesOf_ite_tgt_eq (z : Site d) (L : ℕ) (x : Site d) (G : Edge d → ℝ) :
    ∑ e ∈ edgesOf z L, (if e.tgt = x then G e else 0) =
      ∑ j, if (x - unit j, j) ∈ edgesOf z L then G (x - unit j, j) else 0 :=
  sum_ite_edge_eq_sum_fin _ (fun e => e.tgt = x) (fun j => x - unit j)
    (fun y j => by simp [Edge.tgt, eq_sub_iff_add_eq]) G

/-- The sum over the edges of the cube starting at a vertex `x` is a sum over the `d` edges
`(x, j)`, the terms of those outside the cube being zero. -/
theorem sum_edgesOf_ite_src_eq (z : Site d) (L : ℕ) (x : Site d) (G : Edge d → ℝ) :
    ∑ e ∈ edgesOf z L, (if e.src = x then G e else 0) =
      ∑ j, if (x, j) ∈ edgesOf z L then G (x, j) else 0 :=
  sum_ite_edge_eq_sum_fin _ (fun e => e.src = x) (fun _ => x) (fun _ _ => Iff.rfl) G

/-- **The flux of the Neumann optimizer is divergence free** at every vertex `x`: the extended
flux `e ↦ 1_{e ⊂ □} w_□(e) (c_e ∇u_N(e) − q_{j(e)})` has zero divergence at `x`, since
`ℰ_□(u_N, 1_x) = q · 𝒢_□(1_x)`. -/
theorem sum_tile_flux_sub_eq_zero (c : Edge d → ℝ) (z : Site d) (L : ℕ) (hL : 1 ≤ L)
    (q : Fin d → ℝ) (uN : Site d → ℝ)
    (h : ∀ v : Site d → ℝ, cubeBilin c z L uN v = q ⬝ᵥ cubeMeanGrad z L v)
    (Φ : Edge d → ℝ)
    (hΦ : ∀ e, Φ e = faceWeight z L e * (c e * (uN e.tgt - uN e.src) - q e.2)) (x : Site d) :
    ∑ j, ((if (x - unit j, j) ∈ edgesOf z L then Φ (x - unit j, j) else 0) -
      (if (x, j) ∈ edgesOf z L then Φ (x, j) else 0)) = 0 := by
  classical
  have h1 := h (fun y => if y = x then 1 else 0)
  rw [cubeBilin, dotProduct_cubeMeanGrad_eq_sum_edgesOf] at h1
  have hLd : ((L : ℝ) ^ d)⁻¹ ≠ 0 := by
    have : (0 : ℝ) < L := by exact_mod_cast hL
    positivity
  have h2 := mul_left_cancel₀ hLd h1
  rw [Finset.sum_sub_distrib, ← sum_edgesOf_ite_tgt_eq z L x Φ,
    ← sum_edgesOf_ite_src_eq z L x Φ, ← Finset.sum_sub_distrib]
  have h3 : ∑ e ∈ edgesOf z L, ((if e.tgt = x then Φ e else 0) - (if e.src = x then Φ e else 0)) =
      ∑ e ∈ edgesOf z L, (faceWeight z L e * c e * ((uN e.tgt - uN e.src) *
        ((if e.tgt = x then 1 else 0) - if e.src = x then 1 else 0)) -
      faceWeight z L e *
        (q e.2 * ((if e.tgt = x then 1 else 0) - if e.src = x then 1 else 0))) := by
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hΦ e]
    split_ifs <;> ring
  rw [h3, Finset.sum_sub_distrib, h2, sub_self]

/-- At a vertex `x ∈ openBox d L`, the divergence of the leading term of the trial flow is
`L D` times the second-difference sum of `ū`. -/
theorem sum_leading_flow_sub_eq (D : ℝ) (L : ℕ) (ū : Site d → ℝ) (A : Edge d → ℝ)
    (hA : ∀ e, A e = if e ∈ edgesOf (0 : Site d) L then
      (L : ℝ) * faceWeight 0 L e * D * (ū e.tgt - ū e.src) else 0)
    {x : Site d} (hx : x ∈ openBox d L) :
    ∑ j, (A (x - unit j, j) - A (x, j)) =
      (L : ℝ) * D * ∑ i, (2 * ū x - ū (x + unit i) - ū (x - unit i)) := by
  obtain ⟨hxc, hxb⟩ := (mem_openBox_iff_mem_latticeCube_not_mem_vertexBoundary L x).1 hx
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨h1, h2⟩ := unit_neighbours_mem_latticeCube hxc hxb j
  have hm1 : ((x - unit j, j) : Edge d) ∈ edgesOf (0 : Site d) L := by
    simp only [edgesOf, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
      Edge.tgt, sub_add_cancel]
    exact ⟨h2, hxc⟩
  have hm2 : ((x, j) : Edge d) ∈ edgesOf (0 : Site d) L := by
    simp only [edgesOf, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
      Edge.tgt]
    exact ⟨hxc, h1⟩
  have hw1 : faceWeight (0 : Site d) L (x - unit j, j) = 1 :=
    faceWeight_eq_one_of_endpoint hxc hxb (Or.inl (by simp [Edge.tgt]))
  have hw2 : faceWeight (0 : Site d) L (x, j) = 1 :=
    faceWeight_eq_one_of_endpoint hxc hxb (Or.inr rfl)
  rw [hA, hA, if_pos hm1, if_pos hm2, hw1, hw2]
  simp only [Edge.tgt, Edge.src, sub_add_cancel]
  ring

/-- **The trial pair**: with optimizer pairs
`(u_N(□_y, D ξ_y), u_D(□_y, ξ_y))` on the tiles, `ū` vanishing outside `openBox d L` with
`L² D Σ_i (2ū(x) − ū(x + e_i) − ū(x − e_i)) = F(x)` there, and a flow `I` supported on the edges of
the cube with `L div I = G` on `openBox d L`, the trial function vanishes outside `openBox d L`,
the trial flow is supported on the edges of the cube, and `L div J = F + G` on `openBox d L`
(the tile fluxes are divergence free at every vertex by the Neumann Euler–Lagrange equation). -/
theorem trialPair_spec (c : Edge d → ℝ) (hc : ∀ e, 0 < c e) (D : ℝ) (L r : ℕ)
    (hr : 1 ≤ r) (ū : Site d → ℝ) (uN uD : (Fin d → ℕ) → Site d → ℝ)
    (hpair : ∀ y, IsOptimizerPair c (tileCorner r y) r (fun e _ => hc e) (tileSlope ū r y)
      (D • tileSlope ū r y) (uN y) (uD y))
    (F G : Site d → ℝ) (I : Edge d → ℝ)
    (hū0 : ∀ x, x ∉ openBox d L → ū x = 0)
    (hū : ∀ x ∈ openBox d L,
      (L : ℝ) ^ 2 * D * ∑ i, (2 * ū x - ū (x + unit i) - ū (x - unit i)) = F x)
    (hI0 : ∀ e, e ∉ edgesOf (0 : Site d) L → I e = 0)
    (hI : ∀ x ∈ openBox d L, (L : ℝ) * ∑ j, (I (x - unit j, j) - I (x, j)) = G x) :
    (∀ x, x ∉ openBox d L → trialFunction L r ū uD x = 0) ∧
      (∀ e, e ∉ edgesOf (0 : Site d) L → trialFlow c D L r ū uN I e = 0) ∧
      ∀ x ∈ openBox d L, (L : ℝ) * ∑ j,
        (trialFlow c D L r ū uN I (x - unit j, j) - trialFlow c D L r ū uN I (x, j)) =
          F x + G x := by
  refine ⟨fun x hx => trialFunction_eq_zero_of_not_mem_openBox L r c hc D ū uN uD hpair hū0 hx,
    fun e he => trialFlow_eq_zero_of_not_mem_edgesOf c D L r ū uN I hI0 he, ?_⟩
  intro x hx
  set A : Edge d → ℝ := fun e => if e ∈ edgesOf (0 : Site d) L then
    (L : ℝ) * faceWeight 0 L e * D * (ū e.tgt - ū e.src) else 0 with hA
  set Φ : (Fin d → ℕ) → Edge d → ℝ := fun y e =>
    if e ∈ edgesOf (tileCorner r y) r then faceWeight (tileCorner r y) r e *
      (c e * (uN y e.tgt - uN y e.src) - D * tileSlope ū r y e.2) else 0 with hΦ
  have hT : ∀ e, trialFlow c D L r ū uN I e = A e + (L : ℝ) * ∑ y ∈ tileIndex d L r, Φ y e + I e :=
    fun e => rfl
  have hdiv : ∀ y ∈ tileIndex d L r, ∑ j, (Φ y (x - unit j, j) - Φ y (x, j)) = 0 := by
    intro y _
    exact sum_tile_flux_sub_eq_zero c (tileCorner r y) r hr (D • tileSlope ū r y) (uN y)
      (hpair y).1 (fun e => faceWeight (tileCorner r y) r e *
        (c e * (uN y e.tgt - uN y e.src) - D * tileSlope ū r y e.2)) (fun e => rfl) x
  have hsplit : ∑ j, (trialFlow c D L r ū uN I (x - unit j, j) - trialFlow c D L r ū uN I (x, j)) =
      ∑ j, (A (x - unit j, j) - A (x, j)) +
        (L : ℝ) * ∑ y ∈ tileIndex d L r, ∑ j, (Φ y (x - unit j, j) - Φ y (x, j)) +
        ∑ j, (I (x - unit j, j) - I (x, j)) := by
    have h : ∀ j, trialFlow c D L r ū uN I (x - unit j, j) - trialFlow c D L r ū uN I (x, j) =
        (A (x - unit j, j) - A (x, j)) + (L : ℝ) * ∑ y ∈ tileIndex d L r,
          (Φ y (x - unit j, j) - Φ y (x, j)) + (I (x - unit j, j) - I (x, j)) := by
      intro j
      rw [hT, hT, Finset.sum_sub_distrib]
      ring
    have hcomm : ∑ j, ∑ y ∈ tileIndex d L r, (Φ y (x - unit j, j) - Φ y (x, j)) =
        ∑ y ∈ tileIndex d L r, ∑ j, (Φ y (x - unit j, j) - Φ y (x, j)) := Finset.sum_comm
    rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, hcomm]
  rw [hsplit, Finset.sum_eq_zero hdiv, mul_zero, add_zero, sum_leading_flow_sub_eq D L ū A
    (fun e => rfl) hx]
  have h1 := hū x hx
  have h2 := hI x hx
  linear_combination h1 + h2

end LatticeHC

end
