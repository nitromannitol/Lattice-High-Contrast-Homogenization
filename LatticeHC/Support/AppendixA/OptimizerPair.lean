import LatticeHC.Support.AppendixA.Additivity
import LatticeHC.Support.Lattice.Membership
import LatticeHC.Support.AppendixA.DiffusivityIdentification
import LatticeHC.Support.AppendixA.DirichletOptimizer
import LatticeHC.Support.AppendixA.JResponse
import LatticeHC.Support.AppendixA.NeumannOptimizer

/-!
# The optimizer pair of a lattice cube

The Neumann maximizer `u_N(q)` and the Dirichlet minimizer `u_D(p)` of a lattice cube, packaged by
their defining properties (`IsOptimizerPair`, which always exists): `u_D` and the difference are
harmonic at the vertices off the vertex boundary, the difference is a critical point of
`jFunctional` among such functions, and has energy `2J(□,p,q)` and `jFunctional` value
`J(□,p,q) = ½(p·A_□ p + q·B_□ q) − p·q`.
-/

open LatticeProb Matrix

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- The value `J(□, p, q) = ½(p·A_□ p + q·B_□ q) − p·q` (e:J-response). -/
def jValue (c : Edge d → ℝ) (z : Site d) (L : ℕ) (hc : ∀ e ∈ edgesOf z L, 0 < c e)
    (p q : Fin d → ℝ) : ℝ :=
  (p ⬝ᵥ (coarseA c z L hc *ᵥ p) + q ⬝ᵥ (coarseB c z L hc *ᵥ q)) / 2 - p ⬝ᵥ q

/-- The optimizer pair `(u_N(q), u_D(p))` of a lattice cube, by its defining properties:
`ℰ(u_N, v) = q·𝒢(v)`, `ℰ(u_N) = q·Bq`, `u_D = p·x` on the vertex boundary, `ℰ(u_D) = p·Ap`, and
`ℰ(u_D, v) = 0` for `v` vanishing on the vertex boundary. -/
def IsOptimizerPair (c : Edge d → ℝ) (z : Site d) (L : ℕ) (hc : ∀ e ∈ edgesOf z L, 0 < c e)
    (p q : Fin d → ℝ) (uN uD : Site d → ℝ) : Prop :=
  (∀ v : Site d → ℝ, cubeBilin c z L uN v = q ⬝ᵥ cubeMeanGrad z L v) ∧
    cubeEnergy c z L uN = q ⬝ᵥ (coarseB c z L hc *ᵥ q) ∧
    (∀ x ∈ vertexBoundary z L, uD x = affine p x) ∧
    cubeEnergy c z L uD = p ⬝ᵥ (coarseA c z L hc *ᵥ p) ∧
    ∀ v : Site d → ℝ, (∀ x ∈ vertexBoundary z L, v x = 0) → cubeBilin c z L uD v = 0

/-- Both neighbours `x ± e_j` of a vertex `x` of the cube off its vertex boundary lie in the
cube. -/
theorem unit_neighbours_mem_latticeCube {z x : Site d} {L : ℕ} (hx : x ∈ latticeCube z L)
    (hxb : x ∉ vertexBoundary z L) (j : Fin d) :
    x + unit j ∈ latticeCube z L ∧ x - unit j ∈ latticeCube z L := by
  by_contra hcon
  exact hxb (mem_vertexBoundary_of_unit_not_mem hx j (not_and_or.1 hcon))

/-- An edge `(y, j)` whose coordinates other than `j` agree with those of a vertex `x` off the
vertex boundary lies in no face of the cube. -/
theorem faceCount_eq_zero_of_coord_eq {z x y : Site d} {L : ℕ} (hx : x ∈ latticeCube z L)
    (hxb : x ∉ vertexBoundary z L) (j : Fin d) (hxy : ∀ i, i ≠ j → y i = x i) :
    faceCount z L (y, j) = 0 := by
  classical
  unfold faceCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro i - ⟨hij, hi⟩
  apply hxb
  dsimp only at hi
  rw [hxy i hij] at hi
  rcases hi with hi | hi
  · refine mem_vertexBoundary_of_unit_not_mem hx i (Or.inr fun h => ?_)
    have := ((mem_latticeCube_iff_coord z _ L).1 h i).1
    simp only [Pi.sub_apply, unit, Pi.single_eq_same] at this
    omega
  · refine mem_vertexBoundary_of_unit_not_mem hx i (Or.inl fun h => ?_)
    have := ((mem_latticeCube_iff_coord z _ L).1 h i).2
    simp only [Pi.add_apply, unit, Pi.single_eq_same] at this
    omega

/-- An edge with an endpoint at a vertex `x` of the cube off its vertex boundary has face
weight `1`. -/
theorem faceWeight_eq_one_of_endpoint {z x : Site d} {L : ℕ} (hx : x ∈ latticeCube z L)
    (hxb : x ∉ vertexBoundary z L) {e : Edge d} (he : e.tgt = x ∨ e.src = x) :
    faceWeight z L e = 1 := by
  obtain ⟨y, j⟩ := e
  rw [faceWeight, faceCount_eq_zero_of_coord_eq hx hxb j, pow_zero]
  intro i hij
  rcases he with he | he
  · have := congrFun he i
    simpa [Edge.tgt, unit, hij] using this
  · exact congrFun he i

/-- The sum over the edges of the cube ending at a vertex `x` off its vertex boundary is a sum
over the `d` edges `(x - e_j, j)`. -/
theorem sum_edgesOf_ite_tgt {z x : Site d} {L : ℕ} (hx : x ∈ latticeCube z L)
    (hxb : x ∉ vertexBoundary z L) (G : Edge d → ℝ) :
    ∑ e ∈ edgesOf z L, (if e.tgt = x then G e else 0) = ∑ j, G (x - unit j, j) := by
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' Prod.snd (fun j => (x - unit j, j)) ?_ ?_ ?_ ?_ ?_
  · intro e _
    exact Finset.mem_univ _
  · intro j _
    obtain ⟨h1, h2⟩ := unit_neighbours_mem_latticeCube hx hxb j
    refine Finset.mem_filter.2 ⟨?_, by simp [Edge.tgt]⟩
    simp only [edgesOf, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
      Edge.tgt, sub_add_cancel]
    exact ⟨h2, hx⟩
  · intro e he
    obtain ⟨y, j⟩ := e
    have h : y + unit j = x := (Finset.mem_filter.1 he).2
    simp [← h]
  · intro j _
    rfl
  · intro e he
    obtain ⟨y, j⟩ := e
    have h : y + unit j = x := (Finset.mem_filter.1 he).2
    simp [← h]

/-- The sum over the edges of the cube starting at a vertex `x` off its vertex boundary is a sum
over the `d` edges `(x, j)`. -/
theorem sum_edgesOf_ite_src {z x : Site d} {L : ℕ} (hx : x ∈ latticeCube z L)
    (hxb : x ∉ vertexBoundary z L) (G : Edge d → ℝ) :
    ∑ e ∈ edgesOf z L, (if e.src = x then G e else 0) = ∑ j, G (x, j) := by
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' Prod.snd (fun j => (x, j)) ?_ ?_ ?_ ?_ ?_
  · intro e _
    exact Finset.mem_univ _
  · intro j _
    obtain ⟨h1, h2⟩ := unit_neighbours_mem_latticeCube hx hxb j
    refine Finset.mem_filter.2 ⟨?_, rfl⟩
    simp only [edgesOf, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
      Edge.tgt]
    exact ⟨hx, h1⟩
  · intro e he
    obtain ⟨y, j⟩ := e
    have h : y = x := (Finset.mem_filter.1 he).2
    simp [h]
  · intro j _
    rfl
  · intro e he
    obtain ⟨y, j⟩ := e
    have h : y = x := (Finset.mem_filter.1 he).2
    simp [h]

/-- The summand of `ℰ_□(u, 1_x)` at an edge, for a vertex `x` off the vertex boundary. -/
theorem cubeBilin_term_indicator (c : Edge d → ℝ) (z : Site d) (L : ℕ) (u : Site d → ℝ)
    {x : Site d} (hx : x ∈ latticeCube z L) (hxb : x ∉ vertexBoundary z L) (e : Edge d) :
    faceWeight z L e * c e * ((u e.tgt - u e.src) *
        ((fun y => if y = x then (1 : ℝ) else 0) e.tgt -
          (fun y => if y = x then (1 : ℝ) else 0) e.src)) =
      (if e.tgt = x then c e * (u e.tgt - u e.src) else 0) -
        (if e.src = x then c e * (u e.tgt - u e.src) else 0) := by
  by_cases ht : e.tgt = x
  · by_cases hs : e.src = x
    · simp [ht, hs]
    · rw [faceWeight_eq_one_of_endpoint hx hxb (Or.inl ht)]
      simp [ht, hs]
  · by_cases hs : e.src = x
    · rw [faceWeight_eq_one_of_endpoint hx hxb (Or.inr hs)]
      simp only [ht, hs, if_true, if_false, one_mul]
      ring
    · simp [ht, hs]

/-- The summand of the mean gradient of `1_x` in direction `j` at an edge, for a vertex `x` off
the vertex boundary. -/
theorem meanGrad_term_indicator (z : Site d) (L : ℕ) {x : Site d} (hx : x ∈ latticeCube z L)
    (hxb : x ∉ vertexBoundary z L) (j : Fin d) (e : Edge d) :
    (if e.2 = j then faceWeight z L e * ((fun y => if y = x then (1 : ℝ) else 0) e.tgt -
        (fun y => if y = x then (1 : ℝ) else 0) e.src) else 0) =
      (if e.tgt = x then (if e.2 = j then (1 : ℝ) else 0) else 0) -
        (if e.src = x then (if e.2 = j then (1 : ℝ) else 0) else 0) := by
  by_cases ht : e.tgt = x
  · by_cases hs : e.src = x
    · simp [ht, hs]
    · rw [faceWeight_eq_one_of_endpoint hx hxb (Or.inl ht)]
      by_cases hj : e.2 = j <;> simp [ht, hs, hj]
  · by_cases hs : e.src = x
    · rw [faceWeight_eq_one_of_endpoint hx hxb (Or.inr hs)]
      by_cases hj : e.2 = j <;> simp [ht, hs, hj]
    · simp [ht, hs]

/-- At a vertex `x` of `□` off its vertex boundary, the bilinear energy of `u` against the
indicator of `x` is the conductance Laplacian: `ℰ_□(u, 1_x) = L^{-d} L_c u(x)` (every edge at `x`
lies in `□` and in no face). -/
theorem cubeBilin_indicator_eq (c : Edge d → ℝ) (z : Site d) (L : ℕ) (u : Site d → ℝ)
    (x : Site d) (hx : x ∈ latticeCube z L) (hxb : x ∉ vertexBoundary z L) :
    cubeBilin c z L u (fun y => if y = x then 1 else 0) =
      ((L : ℝ) ^ d)⁻¹ * condLaplacian c u x := by
  unfold cubeBilin
  rw [Finset.sum_congr rfl fun e _ => cubeBilin_term_indicator c z L u hx hxb e,
    Finset.sum_sub_distrib, sum_edgesOf_ite_tgt hx hxb, sum_edgesOf_ite_src hx hxb]
  congr 1
  unfold condLaplacian
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Edge.tgt, Edge.src, sub_add_cancel]
  ring

/-- The mean gradient of the indicator of a vertex off the vertex boundary is zero. -/
theorem cubeMeanGrad_indicator_eq_zero (z : Site d) (L : ℕ) (x : Site d)
    (hx : x ∈ latticeCube z L) (hxb : x ∉ vertexBoundary z L) :
    cubeMeanGrad z L (fun y => if y = x then 1 else 0) = 0 := by
  funext j
  unfold cubeMeanGrad
  rw [Finset.sum_filter, Finset.sum_congr rfl fun e _ => meanGrad_term_indicator z L hx hxb j e,
    Finset.sum_sub_distrib, sum_edgesOf_ite_tgt hx hxb (fun e => if e.2 = j then (1 : ℝ) else 0),
    sum_edgesOf_ite_src hx hxb (fun e => if e.2 = j then (1 : ℝ) else 0), sub_self, mul_zero]
  rfl

/-- The bilinear energy is symmetric. -/
theorem cubeBilin_comm (c : Edge d → ℝ) (z : Site d) (L : ℕ) (u v : Site d → ℝ) :
    cubeBilin c z L u v = cubeBilin c z L v u := by
  unfold cubeBilin
  congr 1
  exact Finset.sum_congr rfl fun e _ => by ring

/-- The Dirichlet part `u_D` of an optimizer pair is `c`-harmonic at the vertices of the cube off
its vertex boundary (the critical-point clause tested against the indicator of the vertex). -/
theorem IsOptimizerPair.condLaplacian_dirichlet_eq_zero {c : Edge d → ℝ} {z : Site d} {L : ℕ}
    {hc : ∀ e ∈ edgesOf z L, 0 < c e} {p q : Fin d → ℝ} {uN uD : Site d → ℝ}
    (h : IsOptimizerPair c z L hc p q uN uD) (hL : 1 ≤ L) {x : Site d}
    (hx : x ∈ latticeCube z L) (hxb : x ∉ vertexBoundary z L) :
    condLaplacian c uD x = 0 := by
  have hδ : ∀ y ∈ vertexBoundary z L, (fun y => if y = x then (1 : ℝ) else 0) y = 0 := by
    intro y hy
    have hyx : y ≠ x := fun hyx => hxb (hyx ▸ hy)
    simp [hyx]
  have hD : cubeBilin c z L uD (fun y => if y = x then 1 else 0) = 0 := h.2.2.2.2 _ hδ
  have hLd : ((L : ℝ) ^ d)⁻¹ ≠ 0 := by
    have : (0 : ℝ) < L := by exact_mod_cast hL
    positivity
  rw [cubeBilin_indicator_eq c z L uD x hx hxb] at hD
  exact (mul_eq_zero.1 hD).resolve_left hLd

/-- The optimizer difference `u_N − u_D` is harmonic at the vertices of `□` off its vertex
boundary. -/
theorem IsOptimizerPair.condLaplacian_eq_zero {c : Edge d → ℝ} {z : Site d} {L : ℕ}
    {hc : ∀ e ∈ edgesOf z L, 0 < c e} {p q : Fin d → ℝ} {uN uD : Site d → ℝ}
    (h : IsOptimizerPair c z L hc p q uN uD) (hL : 1 ≤ L) :
    ∀ x ∈ latticeCube z L, x ∉ vertexBoundary z L →
      condLaplacian c (fun y => uN y - uD y) x = 0 := by
  intro x hx hxb
  have hN : cubeBilin c z L uN (fun y => if y = x then 1 else 0) = 0 := by
    rw [h.1, cubeMeanGrad_indicator_eq_zero z L x hx hxb, dotProduct_zero]
  have hLd : ((L : ℝ) ^ d)⁻¹ ≠ 0 := by
    have : (0 : ℝ) < L := by exact_mod_cast hL
    positivity
  rw [cubeBilin_indicator_eq c z L uN x hx hxb] at hN
  rw [condLaplacian_sub, (mul_eq_zero.1 hN).resolve_left hLd,
    h.condLaplacian_dirichlet_eq_zero hL hx hxb, sub_zero]

/-- The optimizer difference `u_N − u_D` is a critical point of `jFunctional` among functions
harmonic in the interior of `□`. -/
theorem IsOptimizerPair.critical {c : Edge d → ℝ} {z : Site d} {L : ℕ}
    {hc : ∀ e ∈ edgesOf z L, 0 < c e} {p q : Fin d → ℝ} {uN uD : Site d → ℝ}
    (h : IsOptimizerPair c z L hc p q uN uD) (v : Site d → ℝ)
    (hv : ∀ x ∈ latticeCube z L, x ∉ vertexBoundary z L → condLaplacian c v x = 0) :
    -cubeBilin c z L (fun y => uN y - uD y) v - cubeBilin c z L (affine p) v +
      q ⬝ᵥ cubeMeanGrad z L v = 0 := by
  have hw : cubeBilin c z L (fun y => uD y - affine p y) v = 0 :=
    cubeBilin_eq_zero_of_harmonic c z L _ v
      (fun x hx => by simp only [h.2.2.1 x hx, sub_self]) hv
  rw [cubeBilin_sub_left] at hw ⊢
  rw [h.1 v]
  linarith

/-- The energy of the optimizer difference is `2J(□, p, q)` (e:J-response). -/
theorem IsOptimizerPair.cubeEnergy_eq {c : Edge d → ℝ} {z : Site d} {L : ℕ}
    {hc : ∀ e ∈ edgesOf z L, 0 < c e} {p q : Fin d → ℝ} {uN uD : Site d → ℝ}
    (h : IsOptimizerPair c z L hc p q uN uD) (hL : 1 ≤ L) :
    cubeEnergy c z L (fun y => uN y - uD y) = 2 * jValue c z L hc p q := by
  rw [cubeEnergy_neumann_sub_dirichlet c z hL hc p q uN uD h.1 h.2.1 h.2.2.1 h.2.2.2.1]
  unfold jValue
  ring

/-- The value of `jFunctional` at the optimizer difference is `J(□, p, q)`. -/
theorem IsOptimizerPair.jFunctional_eq {c : Edge d → ℝ} {z : Site d} {L : ℕ}
    {hc : ∀ e ∈ edgesOf z L, 0 < c e} {p q : Fin d → ℝ} {uN uD : Site d → ℝ}
    (h : IsOptimizerPair c z L hc p q uN uD) (hL : 1 ≤ L) :
    jFunctional c z L p q (fun y => uN y - uD y) = jValue c z L hc p q := by
  have hE := h.cubeEnergy_eq hL
  have hGa : cubeMeanGrad z L (affine p) = p := cubeMeanGrad_eq_of_boundary z hL p _ fun _ _ => rfl
  have hGD : cubeMeanGrad z L uD = p := cubeMeanGrad_eq_of_boundary z hL p uD h.2.2.1
  have h1 : cubeBilin c z L (affine p) uN = q ⬝ᵥ p := by
    rw [cubeBilin_comm, h.1, hGa]
  have h2 : cubeBilin c z L (affine p) uD = p ⬝ᵥ (coarseA c z L hc *ᵥ p) := by
    have h0 : cubeBilin c z L uD (fun y => uD y - affine p y) = 0 :=
      h.2.2.2.2 _ fun x hx => by simp only [h.2.2.1 x hx, sub_self]
    rw [cubeBilin_sub_right, cubeBilin_self, h.2.2.2.1] at h0
    rw [cubeBilin_comm]
    linarith
  have h3 : q ⬝ᵥ cubeMeanGrad z L uN = q ⬝ᵥ (coarseB c z L hc *ᵥ q) := by
    rw [← h.1 uN, cubeBilin_self, h.2.1]
  unfold jFunctional
  rw [cubeBilin_sub_right, dotProduct_cubeMeanGrad_sub, h1, h2, h3, hGD, hE]
  unfold jValue
  rw [dotProduct_comm q p]
  ring

/-- **Pythagoras for the Dirichlet optimizer**: the energy of its affine boundary data splits as
`ℰ_□(p·x) = ℰ_□(u_D) + ℰ_□(u_D − p·x)`, because the cross term `ℰ_□(u_D, u_D − p·x)` vanishes
(`u_D − p·x` vanishes on the vertex boundary). -/
theorem IsOptimizerPair.cubeEnergy_affine_eq {c : Edge d → ℝ} {z : Site d} {L : ℕ}
    {hc : ∀ e ∈ edgesOf z L, 0 < c e} {p q : Fin d → ℝ} {uN uD : Site d → ℝ}
    (h : IsOptimizerPair c z L hc p q uN uD) :
    cubeEnergy c z L (affine p) =
      cubeEnergy c z L uD + cubeEnergy c z L (fun x => uD x - affine p x) := by
  have h0 := h.2.2.2.2 (fun x => uD x - affine p x) fun x hx => by
    rw [h.2.2.1 x hx, sub_self]
  have h1 := cubeEnergy_sub_eq c z L uD (fun x => uD x - affine p x)
  have h2 : (fun x => uD x - (uD x - affine p x)) = affine p := funext fun x => by ring
  simp only [h2, h0] at h1
  linarith

/-- **The Dirichlet optimizer has at most the energy of its affine boundary data**:
`ℰ_□(u_D) ≤ ℰ_□(p·x)`. -/
theorem IsOptimizerPair.cubeEnergy_le_affine {c : Edge d → ℝ} {z : Site d} {L : ℕ}
    {hc : ∀ e ∈ edgesOf z L, 0 < c e} {p q : Fin d → ℝ} {uN uD : Site d → ℝ}
    (h : IsOptimizerPair c z L hc p q uN uD) :
    cubeEnergy c z L uD ≤ cubeEnergy c z L (affine p) := by
  have h1 := h.cubeEnergy_affine_eq
  have h2 := cubeEnergy_nonneg c z L hc (fun x => uD x - affine p x)
  linarith

/-- **The Dirichlet optimizer minus its affine boundary data has at most the energy of the
latter**: `ℰ_□(u_D − p·x) ≤ ℰ_□(p·x)`. -/
theorem IsOptimizerPair.cubeEnergy_sub_affine_le {c : Edge d → ℝ} {z : Site d} {L : ℕ}
    {hc : ∀ e ∈ edgesOf z L, 0 < c e} {p q : Fin d → ℝ} {uN uD : Site d → ℝ}
    (h : IsOptimizerPair c z L hc p q uN uD) :
    cubeEnergy c z L (fun x => uD x - affine p x) ≤ cubeEnergy c z L (affine p) := by
  have h1 := h.cubeEnergy_affine_eq
  have h2 := cubeEnergy_nonneg c z L hc uD
  linarith

/-- Every lattice cube with positive conductances has an optimizer pair. -/
theorem exists_isOptimizerPair (c : Edge d → ℝ) (z : Site d) (L : ℕ)
    (hc : ∀ e ∈ edgesOf z L, 0 < c e) (p q : Fin d → ℝ) :
    ∃ uN uD : Site d → ℝ, IsOptimizerPair c z L hc p q uN uD := by
  obtain ⟨uN, hN1, hN2⟩ := exists_neumann_maximizer c z L hc q
  obtain ⟨uD, hD1, hD2, hD3⟩ := exists_dirichlet_minimizer c z L hc p
  exact ⟨uN, uD, hN1, hN2, hD1, hD2, hD3⟩

end LatticeHC

end
