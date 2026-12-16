import LatticeHC.Support.AppendixA.CoarseDefs
import LatticeHC.Support.Lattice.Membership

/-!
# Identification of the effective conductivity

The bilinear energy of a harmonic function against an affine one vanishes on a cube, the integral of
a
quadratic form is controlled by the `L¹` distance of matrices, and a symmetric matrix whose
quadratic
form is pinned between `D - ε` and `D + ε` for every `ε > 0` is `D Id` (`l:diffusivity`).
-/

universe u

open MeasureTheory ProbabilityTheory Filter Topology LatticeProb Matrix
open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- A site of the cube off the vertex boundary lies in no face of the cube, so each edge `(x, j)`
starting there has `faceCount = 0`. -/
private lemma faceCount_eq_zero_of_not_mem_vertexBoundary (z : Site d) (L : ℕ) {x : Site d}
    (hx : x ∈ latticeCube z L) (hnb : x ∉ vertexBoundary z L) (j : Fin d) :
    faceCount z L (x, j) = 0 := by
  classical
  unfold faceCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro i - ⟨-, hi⟩
  apply hnb
  dsimp only at hi
  rcases hi with hi | hi
  · refine mem_vertexBoundary_of_unit_not_mem hx i (Or.inr fun h => ?_)
    have := ((mem_latticeCube_iff_coord z _ L).1 h i).1
    simp [unit] at this
    omega
  · refine mem_vertexBoundary_of_unit_not_mem hx i (Or.inl fun h => ?_)
    have := ((mem_latticeCube_iff_coord z _ L).1 h i).2
    simp [unit] at this
    omega

/-- The face weight of an edge of the cube with an endpoint off the vertex boundary is `1`. -/
private lemma faceWeight_eq_one_of_mem_edgesOf (z : Site d) (L : ℕ) {x : Site d} {j : Fin d}
    (he : (x, j) ∈ edgesOf z L)
    (h : x ∉ vertexBoundary z L ∨ x + unit j ∉ vertexBoundary z L) :
    faceWeight z L (x, j) = 1 := by
  obtain ⟨h1, h2⟩ := (mem_edgesOf_iff z L x j).1 he
  rcases h with h | h
  · rw [faceWeight, faceCount_eq_zero_of_not_mem_vertexBoundary z L h1 h j, pow_zero]
  · have h3 := faceCount_eq_zero_of_not_mem_vertexBoundary z L h2 h j
    rw [← faceWeight_add_unit z L x j, faceWeight, h3, pow_zero]

/-- On an edge of the cube, the face weight may be dropped from the summand of `ℰ_□(w, v)` when
`w` vanishes on the vertex boundary: an edge with an endpoint off the vertex boundary has weight
`1`, and an edge with both endpoints on it has `∇w = 0`. -/
private lemma faceWeight_mul_term_eq (c : Edge d → ℝ) (z : Site d) (L : ℕ) (w v : Site d → ℝ)
    (hw : ∀ x ∈ vertexBoundary z L, w x = 0) {x : Site d} {j : Fin d}
    (he : (x, j) ∈ edgesOf z L) :
    faceWeight z L (x, j) * c (x, j) * ((w (x + unit j) - w x) * (v (x + unit j) - v x)) =
      c (x, j) * ((w (x + unit j) - w x) * (v (x + unit j) - v x)) := by
  by_cases hb : x ∈ vertexBoundary z L ∧ x + unit j ∈ vertexBoundary z L
  · rw [hw x hb.1, hw _ hb.2]
    simp
  · rw [faceWeight_eq_one_of_mem_edgesOf z L he (not_and_or.1 hb), one_mul]

/-- Summation by parts along `e_j`: if `w` vanishes at every site of `C` whose `e_j`-neighbour on
either side is outside `C`, then `Σ_{x ∈ C} w(x) (F(x - e_j) - F(x))` equals
`Σ_{x ∈ C, x + e_j ∈ C} (w(x + e_j) - w(x)) F(x)`. -/
private lemma sum_mul_sub_shift (C : Finset (Site d)) (j : Fin d) (w F : Site d → ℝ)
    (hT : ∀ x ∈ C, x + unit j ∉ C → w x = 0) (hB : ∀ x ∈ C, x - unit j ∉ C → w x = 0) :
    ∑ x ∈ C, w x * (F (x - unit j) - F x) =
      ∑ x ∈ C.filter (fun x => x + unit j ∈ C), (w (x + unit j) - w x) * F x := by
  classical
  set S := C.filter (fun x => x + unit j ∈ C) with hS
  have hinj : Set.InjOn (fun x : Site d => x + unit j) (S : Set (Site d)) :=
    fun a _ b _ hab => add_right_cancel hab
  have h1 : ∑ x ∈ C, w x * F (x - unit j) = ∑ x ∈ S, w (x + unit j) * F x := by
    have himg : ∑ y ∈ S.image (fun x => x + unit j), w y * F (y - unit j) =
        ∑ x ∈ S, w (x + unit j) * F x := by
      rw [Finset.sum_image hinj]
      exact Finset.sum_congr rfl fun x _ => by rw [add_sub_cancel_right]
    rw [← himg]
    symm
    refine Finset.sum_subset ?_ ?_
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      exact (Finset.mem_filter.1 hx).2
    · intro y hyC hyS
      have hy : y - unit j ∉ C := fun hm => hyS (Finset.mem_image.2
        ⟨y - unit j, Finset.mem_filter.2 ⟨hm, by simpa using hyC⟩, by simp⟩)
      rw [hB y hyC hy, zero_mul]
  have h2 : ∑ x ∈ S, w x * F x = ∑ x ∈ C, w x * F x := by
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro x hxC hxS
    have hx : x + unit j ∉ C := fun hm => hxS (Finset.mem_filter.2 ⟨hxC, hm⟩)
    rw [hT x hxC hx, zero_mul]
  simp only [mul_sub, Finset.sum_sub_distrib, sub_mul, h1, ← h2]

/-- **Green's formula on the cube** (proof of `l:diffusivity`, "`E ℰ_□(u_D - v_p)`…"):
if `w` vanishes on the vertex boundary of `□` and `v` is `c`-harmonic at the vertices of `□` off
the vertex boundary, then `ℰ_□(w, v) = 0`. Route: an edge with an endpoint off the vertex boundary
lies in no face, so `w_□(e) = 1` (`faceCount = 0`); an edge with both endpoints on the vertex
boundary has `∇w = 0`; then summation by parts gives
`L^d ℰ_□(w, v) = Σ_{x interior} w(x) L_c v(x)` (compare `sum_weight_mul_sub_eq_zero`,
`sum_edgesOf_filter` in `CoarseDuality`). -/
theorem cubeBilin_eq_zero_of_harmonic (c : Edge d → ℝ) (z : Site d) (L : ℕ) (w v : Site d → ℝ)
    (hw : ∀ x ∈ vertexBoundary z L, w x = 0)
    (hv : ∀ x ∈ latticeCube z L, x ∉ vertexBoundary z L → condLaplacian c v x = 0) :
    cubeBilin c z L w v = 0 := by
  classical
  have hterm : ∀ e ∈ edgesOf z L,
      faceWeight z L e * c e * ((w e.tgt - w e.src) * (v e.tgt - v e.src)) =
        c e * ((w e.tgt - w e.src) * (v e.tgt - v e.src)) := fun e he => by
    obtain ⟨x, j⟩ := e
    exact faceWeight_mul_term_eq c z L w v hw he
  have hbdry : ∀ j : Fin d, ∀ x ∈ latticeCube z L,
      (x + unit j ∉ latticeCube z L ∨ x - unit j ∉ latticeCube z L) → w x = 0 :=
    fun j x hx h => hw x (mem_vertexBoundary_of_unit_not_mem hx j h)
  have hlap : ∀ x ∈ latticeCube z L, w x * condLaplacian c v x = 0 := by
    intro x hx
    by_cases hb : x ∈ vertexBoundary z L
    · rw [hw x hb, zero_mul]
    · rw [hv x hx hb, mul_zero]
  have hsum : ∑ e ∈ edgesOf z L, c e * ((w e.tgt - w e.src) * (v e.tgt - v e.src)) = 0 := by
    calc ∑ e ∈ edgesOf z L, c e * ((w e.tgt - w e.src) * (v e.tgt - v e.src))
        = ∑ j : Fin d, ∑ e ∈ (edgesOf z L).filter (fun e => e.2 = j),
            c e * ((w e.tgt - w e.src) * (v e.tgt - v e.src)) :=
          (Finset.sum_fiberwise (edgesOf z L) Prod.snd _).symm
      _ = ∑ j : Fin d, ∑ x ∈ (latticeCube z L).filter (fun x => x + unit j ∈ latticeCube z L),
            (w (x + unit j) - w x) * (c (x, j) * (v (x + unit j) - v x)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [sum_edgesOf_filter]
          refine Finset.sum_congr rfl fun x _ => ?_
          simp only [Edge.tgt, Edge.src]
          ring
      _ = ∑ j : Fin d, ∑ x ∈ latticeCube z L, w x * (c (x - unit j, j) *
            (v (x - unit j + unit j) - v (x - unit j)) - c (x, j) * (v (x + unit j) - v x)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← sum_mul_sub_shift (latticeCube z L) j w
            (fun x => c (x, j) * (v (x + unit j) - v x))
            (fun x hx h => hbdry j x hx (Or.inl h)) (fun x hx h => hbdry j x hx (Or.inr h))]
      _ = ∑ x ∈ latticeCube z L, w x * condLaplacian c v x := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [condLaplacian, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [sub_add_cancel]
          ring
      _ = 0 := Finset.sum_eq_zero hlap
  unfold cubeBilin
  rw [Finset.sum_congr rfl hterm, hsum, mul_zero]

/-- **A quadratic-form bound from an `L¹` bound on the matrices.** If
`E‖X - D Id‖ ≤ ε` and the entries of `X` are integrable then `E p·X p ≤ (D + ε)|p|²`. Route:
`p·Xp - D|p|² = p·(X - D)p ≤ ‖X - D‖ |p|²`; for integrable `g`, `∫ g ≤ (∫⁻ ofReal g).toReal`. -/
theorem integral_form_le_of_lintegral_norm_sub_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (X : Ω → Matrix (Fin d) (Fin d) ℝ)
    (hX : ∀ i j, Integrable (fun ω => X ω i j) μ) {D ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∫⁻ ω, ‖X ω - D • (1 : Matrix (Fin d) (Fin d) ℝ)‖ₑ ∂μ ≤ ENNReal.ofReal ε)
    (p : Fin d → ℝ) :
    ∫ ω, p ⬝ᵥ (X ω *ᵥ p) ∂μ ≤ D * (p ⬝ᵥ p) + ε * (p ⬝ᵥ p) := by
  classical
  set s : ℝ := p ⬝ᵥ p with hs_def
  have hs : 0 ≤ s := Finset.sum_nonneg fun i _ => mul_self_nonneg (p i)
  have hg : Integrable (fun ω => p ⬝ᵥ (X ω *ᵥ p)) μ := by
    simp only [dotProduct, Matrix.mulVec]
    refine integrable_finsetSum _ fun i _ => ?_
    refine Integrable.const_mul ?_ _
    refine integrable_finsetSum _ fun j _ => ?_
    exact (hX i j).mul_const _
  have hh : Integrable (fun ω => p ⬝ᵥ (X ω *ᵥ p) - D * s) μ := hg.sub (integrable_const _)
  have hpt : ∀ ω, p ⬝ᵥ (X ω *ᵥ p) - D * s ≤ ‖X ω - D • (1 : Matrix (Fin d) (Fin d) ℝ)‖ * s := by
    intro ω
    have h1 : p ⬝ᵥ ((X ω - D • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ p) =
        p ⬝ᵥ (X ω *ᵥ p) - D * s := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul]
    rw [← h1]
    exact (le_abs_self _).trans (abs_dotProduct_mulVec_le_opNorm _ _)
  have hlin : ∫⁻ ω, ENNReal.ofReal (p ⬝ᵥ (X ω *ᵥ p) - D * s) ∂μ ≤ ENNReal.ofReal (ε * s) := by
    calc ∫⁻ ω, ENNReal.ofReal (p ⬝ᵥ (X ω *ᵥ p) - D * s) ∂μ
        ≤ ∫⁻ ω, ‖X ω - D • (1 : Matrix (Fin d) (Fin d) ℝ)‖ₑ * ENNReal.ofReal s ∂μ := by
          refine lintegral_mono fun ω => ?_
          calc ENNReal.ofReal (p ⬝ᵥ (X ω *ᵥ p) - D * s)
              ≤ ENNReal.ofReal (‖X ω - D • (1 : Matrix (Fin d) (Fin d) ℝ)‖ * s) :=
                ENNReal.ofReal_le_ofReal (hpt ω)
            _ = ‖X ω - D • (1 : Matrix (Fin d) (Fin d) ℝ)‖ₑ * ENNReal.ofReal s := by
                rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
      _ = (∫⁻ ω, ‖X ω - D • (1 : Matrix (Fin d) (Fin d) ℝ)‖ₑ ∂μ) * ENNReal.ofReal s :=
          lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal ε * ENNReal.ofReal s := by gcongr
      _ = ENNReal.ofReal (ε * s) := (ENNReal.ofReal_mul hε0).symm
  have hint : ∫ ω, (p ⬝ᵥ (X ω *ᵥ p) - D * s) ∂μ ≤ ε * s := by
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hh]
    calc (∫⁻ ω, ENNReal.ofReal (p ⬝ᵥ (X ω *ᵥ p) - D * s) ∂μ).toReal -
          (∫⁻ ω, ENNReal.ofReal (-(p ⬝ᵥ (X ω *ᵥ p) - D * s)) ∂μ).toReal
        ≤ (∫⁻ ω, ENNReal.ofReal (p ⬝ᵥ (X ω *ᵥ p) - D * s) ∂μ).toReal :=
          sub_le_self _ ENNReal.toReal_nonneg
      _ ≤ (ENNReal.ofReal (ε * s)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin
      _ = ε * s := ENNReal.toReal_ofReal (mul_nonneg hε0 hs)
  rw [integral_sub hg (integrable_const _), integral_const] at hint
  simp only [probReal_univ, one_smul] at hint
  linarith

/-- **The scalar matrix between `D` and `D`**: a symmetric positive definite `S` with
`S ⪯ D Id` and `|Sp|² ≥ D p·Sp` for all `p` (that is, `S ⪯ D` and `S ⪰ (S D⁻¹ S)`-type bound
`p·Sp ≤ D⁻¹|Sp|²`) equals `D Id`. Route: for an eigenvector `p` of `S` with eigenvalue `λ > 0`:
`λ ≤ D` and `λ|p|² ≤ D⁻¹λ²|p|²` give `λ = D`; `S` is symmetric, hence diagonalizable
(`Matrix.IsHermitian.spectral_theorem`). -/
theorem eq_smul_one_of_quadratic_bounds {S : Matrix (Fin d) (Fin d) ℝ} {D : ℝ} (hD : 0 < D)
    (hS : S.IsSymm) (hpos : ∀ p : Fin d → ℝ, p ≠ 0 → 0 < p ⬝ᵥ (S *ᵥ p))
    (h1 : ∀ p : Fin d → ℝ, p ⬝ᵥ (S *ᵥ p) ≤ D * (p ⬝ᵥ p))
    (h2 : ∀ p : Fin d → ℝ, p ⬝ᵥ (S *ᵥ p) ≤ D⁻¹ * ((S *ᵥ p) ⬝ᵥ (S *ᵥ p))) :
    S = D • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  classical
  have hsymm : ∀ u v : Fin d → ℝ, u ⬝ᵥ (S *ᵥ v) = v ⬝ᵥ (S *ᵥ u) := by
    intro u v
    have h : u ᵥ* S = S *ᵥ u := by rw [← Matrix.vecMul_transpose S u, hS.eq]
    rw [Matrix.dotProduct_mulVec, h, dotProduct_comm]
  have h0 : ∀ p : Fin d → ℝ, 0 ≤ p ⬝ᵥ (S *ᵥ p) := by
    intro p
    by_cases hp : p = 0
    · simp [hp]
    · exact (hpos p hp).le
  have hnn : ∀ u : Fin d → ℝ, 0 ≤ u ⬝ᵥ u := fun u =>
    Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)
  -- the quadratic form of `S²` is `D` times that of `S`
  have hsq : ∀ p : Fin d → ℝ, (S *ᵥ p) ⬝ᵥ (S *ᵥ p) = D * (p ⬝ᵥ (S *ᵥ p)) := by
    intro p
    have hcs : ∀ t : ℝ, 0 ≤ ((S *ᵥ p) ⬝ᵥ (S *ᵥ (S *ᵥ p))) * (t * t) +
        2 * ((S *ᵥ p) ⬝ᵥ (S *ᵥ p)) * t + p ⬝ᵥ (S *ᵥ p) := by
      intro t
      have h := h0 (p + t • (S *ᵥ p))
      have e : (p + t • (S *ᵥ p)) ⬝ᵥ (S *ᵥ (p + t • (S *ᵥ p))) =
          ((S *ᵥ p) ⬝ᵥ (S *ᵥ (S *ᵥ p))) * (t * t) +
            2 * ((S *ᵥ p) ⬝ᵥ (S *ᵥ p)) * t + p ⬝ᵥ (S *ᵥ p) := by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
          dotProduct_add, smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct,
          hsymm p (S *ᵥ p)]
        simp only [smul_eq_mul]
        ring
      rwa [e] at h
    have hd := discrim_le_zero hcs
    unfold discrim at hd
    have hc : (S *ᵥ p) ⬝ᵥ (S *ᵥ (S *ᵥ p)) ≤ D * ((S *ᵥ p) ⬝ᵥ (S *ᵥ p)) := h1 (S *ᵥ p)
    have hb0 := hnn (S *ᵥ p)
    have ha0 := h0 p
    have hle : (S *ᵥ p) ⬝ᵥ (S *ᵥ p) ≤ D * (p ⬝ᵥ (S *ᵥ p)) := by
      rcases hb0.eq_or_lt with hb | hb
      · rw [← hb]
        exact mul_nonneg hD.le ha0
      · have hbb : ((S *ᵥ p) ⬝ᵥ (S *ᵥ p)) * ((S *ᵥ p) ⬝ᵥ (S *ᵥ p)) ≤
            (D * (p ⬝ᵥ (S *ᵥ p))) * ((S *ᵥ p) ⬝ᵥ (S *ᵥ p)) := by
          calc ((S *ᵥ p) ⬝ᵥ (S *ᵥ p)) * ((S *ᵥ p) ⬝ᵥ (S *ᵥ p))
              ≤ (p ⬝ᵥ (S *ᵥ p)) * ((S *ᵥ p) ⬝ᵥ (S *ᵥ (S *ᵥ p))) := by linarith
            _ ≤ (p ⬝ᵥ (S *ᵥ p)) * (D * ((S *ᵥ p) ⬝ᵥ (S *ᵥ p))) :=
                mul_le_mul_of_nonneg_left hc ha0
            _ = (D * (p ⬝ᵥ (S *ᵥ p))) * ((S *ᵥ p) ⬝ᵥ (S *ᵥ p)) := by ring
        exact le_of_mul_le_mul_right hbb hb
    have hge : D * (p ⬝ᵥ (S *ᵥ p)) ≤ (S *ᵥ p) ⬝ᵥ (S *ᵥ p) := by
      calc D * (p ⬝ᵥ (S *ᵥ p)) ≤ D * (D⁻¹ * ((S *ᵥ p) ⬝ᵥ (S *ᵥ p))) :=
            mul_le_mul_of_nonneg_left (h2 p) hD.le
        _ = (S *ᵥ p) ⬝ᵥ (S *ᵥ p) := by rw [← mul_assoc, mul_inv_cancel₀ hD.ne', one_mul]
    exact le_antisymm hle hge
  -- polarization
  have hpol : ∀ p q : Fin d → ℝ, (S *ᵥ p) ⬝ᵥ (S *ᵥ q) = D * (p ⬝ᵥ (S *ᵥ q)) := by
    intro p q
    have h := hsq (p + q)
    rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_add,
      add_dotProduct, add_dotProduct, hsq p, hsq q, dotProduct_comm (S *ᵥ q) (S *ᵥ p),
      hsymm q p] at h
    linarith
  have hfix : ∀ p : Fin d → ℝ, S *ᵥ p = D • p := by
    intro p
    set r : Fin d → ℝ := S *ᵥ p - D • p with hr
    have hr0 : r ⬝ᵥ (S *ᵥ r) = 0 := by
      rw [hr, sub_dotProduct, smul_dotProduct, smul_eq_mul, hpol p r, sub_self]
    by_contra hne
    have hr1 : r ≠ 0 := fun h => hne (sub_eq_zero.1 h)
    exact (hpos r hr1).ne' hr0
  refine Matrix.ext_of_mulVec_single fun i => ?_
  rw [hfix, Matrix.smul_mulVec, Matrix.one_mulVec]

end LatticeHC

end
