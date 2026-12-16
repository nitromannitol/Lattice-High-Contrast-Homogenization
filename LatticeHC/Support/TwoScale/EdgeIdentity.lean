import LatticeHC.Support.TwoScale.TrialPair

/-!
# The edge identity of the duality gap

Step 3 of the proof of `e:general-dirichlet` and `e:general-bracket`: on every edge `e` of the cube,
`L w_e c_e ∇φ(e) − J_e` is the sum over the tiles containing `e` of `L w_y(e)((c_e − D)(∇ū(e) − ξ_y)
− c_e ∇(u_N − u_D)(e))`, plus `L ρ_e (c_e − D) ∇ū(e)` with `ρ_e = w_e − Σ_y w_y(e)`, minus `I_e`:
inside a tile the tile weight equals the global one wherever `∇(u_D − ξ·x)` can be nonzero.
The dichotomy `sub_slope_eq_zero_or_faceWeight_eq_one` and the formula
`faceWeight_mul_trialFunction_grad_eq` for the gradient of the trial function against the cube's
face weight are the two ingredients of this inside-the-tile comparison.
-/

open LatticeProb

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- On an edge of a subcube whose vertex boundary carries the affine function `ξ·x`, either the
slope error `∇u(e) − ξ_{j(e)}` vanishes or the face weights of the subcube and of the big cube both
equal one (an endpoint off the vertex boundary of the subcube is interior to the big cube). -/
theorem sub_slope_eq_zero_or_faceWeight_eq_one {z : Site d} {R L : ℕ}
    (hsub : latticeCube z R ⊆ latticeCube (0 : Site d) L) (ξ : Fin d → ℝ) (u : Site d → ℝ)
    (hb : ∀ x ∈ vertexBoundary z R, u x = affine ξ x) {e : Edge d} (he : e ∈ edgesOf z R) :
    (u e.tgt - u e.src) - ξ e.2 = 0 ∨
      (faceWeight z R e = 1 ∧ faceWeight (0 : Site d) L e = 1) := by
  obtain ⟨hs, ht⟩ := mem_edgesOf_iff_endpoints_mem.1 he
  by_cases hbd : e.src ∈ vertexBoundary z R ∧ e.tgt ∈ vertexBoundary z R
  · left
    rw [hb _ hbd.1, hb _ hbd.2, affine_tgt_sub_src, sub_self]
  · right
    have hone : ∃ x ∈ latticeCube z R, x ∉ vertexBoundary z R ∧ (e.tgt = x ∨ e.src = x) := by
      by_cases h1 : e.src ∈ vertexBoundary z R
      · exact ⟨e.tgt, ht, fun h => hbd ⟨h1, h⟩, Or.inl rfl⟩
      · exact ⟨e.src, hs, h1, Or.inr rfl⟩
    obtain ⟨x, hx, hxb, hxe⟩ := hone
    have hxb' : x ∉ vertexBoundary (0 : Site d) L := fun h =>
      hxb (mem_vertexBoundary_of_mem_subcube hsub hx h)
    exact ⟨faceWeight_eq_one_of_endpoint hx hxb hxe,
      faceWeight_eq_one_of_endpoint (hsub hx) hxb' hxe⟩

/-- **The face weight of the cube against a tile term** (the key step of the edge identity): if `u =
ξ·x` on the vertex boundary of a subcube `z + {0, …, R}^d` of `{0, …, L}^d`, then, for the subcube
term `1_{□'}(u − ξ·x)` extended by zero, the cube's face weight times its gradient along `e` equals
the subcube's face weight times `∇u(e) − ξ_{j(e)}` if `e` is an edge of the subcube, and `0`
otherwise. -/
theorem faceWeight_mul_extension_grad_eq {z : Site d} {R L : ℕ}
    (hsub : latticeCube z R ⊆ latticeCube (0 : Site d) L) (ξ : Fin d → ℝ) (u : Site d → ℝ)
    (hb : ∀ x ∈ vertexBoundary z R, u x = affine ξ x) (e : Edge d) :
    faceWeight (0 : Site d) L e *
        ((if e.tgt ∈ latticeCube z R then u e.tgt - affine ξ e.tgt else 0) -
          (if e.src ∈ latticeCube z R then u e.src - affine ξ e.src else 0)) =
      if e ∈ edgesOf z R then faceWeight z R e * ((u e.tgt - u e.src) - ξ e.2) else 0 := by
  have haff := affine_tgt_sub_src ξ e
  by_cases he : e ∈ edgesOf z R
  · obtain ⟨hs, ht⟩ := mem_edgesOf_iff_endpoints_mem.1 he
    rw [if_pos he, if_pos ht, if_pos hs]
    rcases sub_slope_eq_zero_or_faceWeight_eq_one hsub ξ u hb he with h | ⟨hz, h0⟩
    · linear_combination (faceWeight (0 : Site d) L e - faceWeight z R e) * h -
        faceWeight (0 : Site d) L e * haff
    · rw [hz, h0]
      linear_combination (-1 : ℝ) * haff
  · rw [if_neg he]
    refine mul_eq_zero_of_right _ ?_
    by_cases hs : e.src ∈ latticeCube z R
    · have ht : e.tgt ∉ latticeCube z R := fun ht => he (mem_edgesOf_iff_endpoints_mem.2 ⟨hs, ht⟩)
      have hsb : e.src ∈ vertexBoundary z R :=
        mem_vertexBoundary_of_unit_not_mem hs e.2 (Or.inl ht)
      rw [if_pos hs, if_neg ht, hb _ hsb, sub_self, sub_zero]
    · by_cases ht : e.tgt ∈ latticeCube z R
      · have htb : e.tgt ∈ vertexBoundary z R := by
          refine mem_vertexBoundary_of_unit_not_mem ht e.2 (Or.inr ?_)
          have : e.tgt - unit e.2 = e.src := by simp [Edge.tgt, Edge.src]
          rwa [this]
        rw [if_neg hs, if_pos ht, hb _ htb, sub_self, zero_sub, neg_zero]
      · rw [if_neg hs, if_neg ht, sub_self]

/-- **The gradient of the trial function against the face weight of the cube**: for every edge `e`,
`w_e ∇φ(e) = w_e ∇ū(e) + Σ_{y ∋ e} w_y(e)(∇u_D(□_y)(e) − ξ_{y,j(e)})`. -/
theorem faceWeight_mul_trialFunction_grad_eq (L r : ℕ) (ū : Site d → ℝ)
    (uD : (Fin d → ℕ) → Site d → ℝ)
    (hb : ∀ y ∈ tileIndex d L r, ∀ x ∈ vertexBoundary (tileCorner r y) r,
      uD y x = affine (tileSlope ū r y) x) (e : Edge d) :
    faceWeight (0 : Site d) L e * (trialFunction L r ū uD e.tgt - trialFunction L r ū uD e.src) =
      faceWeight (0 : Site d) L e * (ū e.tgt - ū e.src) + ∑ y ∈ tileIndex d L r,
        (if e ∈ edgesOf (tileCorner r y) r then faceWeight (tileCorner r y) r e *
          ((uD y e.tgt - uD y e.src) - tileSlope ū r y e.2) else 0) := by
  have key : ∀ y ∈ tileIndex d L r, faceWeight 0 L e *
      ((if e.tgt ∈ latticeCube (tileCorner r y) r then uD y e.tgt - affine (tileSlope ū r y) e.tgt
          else 0) -
        (if e.src ∈ latticeCube (tileCorner r y) r then uD y e.src - affine (tileSlope ū r y) e.src
          else 0)) =
      if e ∈ edgesOf (tileCorner r y) r then faceWeight (tileCorner r y) r e *
        ((uD y e.tgt - uD y e.src) - tileSlope ū r y e.2) else 0 := fun y hy =>
    faceWeight_mul_extension_grad_eq (latticeCube_tile_subset hy) _ _ (hb y hy) e
  set S : ℝ := ∑ y ∈ tileIndex d L r,
    ((if e.tgt ∈ latticeCube (tileCorner r y) r then uD y e.tgt - affine (tileSlope ū r y) e.tgt
        else 0) -
      (if e.src ∈ latticeCube (tileCorner r y) r then uD y e.src - affine (tileSlope ū r y) e.src
        else 0)) with hSdef
  have hS : faceWeight 0 L e * S = ∑ y ∈ tileIndex d L r,
      (if e ∈ edgesOf (tileCorner r y) r then faceWeight (tileCorner r y) r e *
        ((uD y e.tgt - uD y e.src) - tileSlope ū r y e.2) else 0) := by
    rw [hSdef, Finset.mul_sum]
    exact Finset.sum_congr rfl key
  have hdiff : trialFunction L r ū uD e.tgt - trialFunction L r ū uD e.src =
      (ū e.tgt - ū e.src) + S := by
    rw [hSdef, Finset.sum_sub_distrib]
    unfold trialFunction
    ring
  rw [hdiff, mul_add, hS]

/-- **The edge identity of the duality gap** (Step 3 of the proof of
`e:general-dirichlet` and `e:general-bracket`): for every edge `e` of `{0, …, L}^d`,
with `ρ_e = w_e − Σ_y w_y(e)`,
`L w_e c_e ∇φ(e) − J_e = L Σ_y w_y(e)((c_e − D)(∇ū(e) − ξ_y) − c_e ∇(u_N − u_D)(e))
+ L ρ_e (c_e − D) ∇ū(e) − I_e`: on the edges of a tile the tile's face weight equals the global
one wherever `∇(u_D − ξ_y·x)` can be nonzero (an endpoint off the tile's vertex boundary is
interior to the cube), and `u_D − ξ_y·x` vanishes on the tile's vertex boundary. -/
theorem trial_edge_identity (c : Edge d → ℝ) (hc : ∀ e, 0 < c e) (D : ℝ) (L r : ℕ)
    (ū : Site d → ℝ) (uN uD : (Fin d → ℕ) → Site d → ℝ)
    (hpair : ∀ y, IsOptimizerPair c (tileCorner r y) r (fun e _ => hc e) (tileSlope ū r y)
      (D • tileSlope ū r y) (uN y) (uD y))
    (I : Edge d → ℝ) (e : Edge d) (he : e ∈ edgesOf (0 : Site d) L) :
    (L : ℝ) * faceWeight 0 L e * c e *
        (trialFunction L r ū uD e.tgt - trialFunction L r ū uD e.src) -
        trialFlow c D L r ū uN I e =
      (L : ℝ) * ∑ y ∈ tileIndex d L r,
          (if e ∈ edgesOf (tileCorner r y) r then faceWeight (tileCorner r y) r e *
            ((c e - D) * ((ū e.tgt - ū e.src) - tileSlope ū r y e.2) -
              c e * ((uN y e.tgt - uD y e.tgt) - (uN y e.src - uD y e.src))) else 0) +
        (L : ℝ) * (faceWeight 0 L e - ∑ y ∈ tileIndex d L r,
            (if e ∈ edgesOf (tileCorner r y) r then faceWeight (tileCorner r y) r e else 0)) *
          ((c e - D) * (ū e.tgt - ū e.src)) - I e := by
  have h0 := faceWeight_mul_trialFunction_grad_eq L r ū uD (fun y hy => (hpair y).2.2.1) e
  have hC : ∑ y ∈ tileIndex d L r,
        (if e ∈ edgesOf (tileCorner r y) r then faceWeight (tileCorner r y) r e *
          ((c e - D) * ((ū e.tgt - ū e.src) - tileSlope ū r y e.2) -
            c e * ((uN y e.tgt - uD y e.tgt) - (uN y e.src - uD y e.src))) else 0) =
      c e * ∑ y ∈ tileIndex d L r,
        (if e ∈ edgesOf (tileCorner r y) r then faceWeight (tileCorner r y) r e *
          ((uD y e.tgt - uD y e.src) - tileSlope ū r y e.2) else 0) -
      ∑ y ∈ tileIndex d L r,
        (if e ∈ edgesOf (tileCorner r y) r then faceWeight (tileCorner r y) r e *
          (c e * (uN y e.tgt - uN y e.src) - D * tileSlope ū r y e.2) else 0) +
      (c e - D) * (ū e.tgt - ū e.src) * ∑ y ∈ tileIndex d L r,
        (if e ∈ edgesOf (tileCorner r y) r then faceWeight (tileCorner r y) r e else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> ring
  rw [hC]
  unfold trialFlow
  rw [if_pos he]
  linear_combination ((L : ℝ) * c e) * h0

end LatticeHC

end
