import LatticeHC.Support.TwoScale.EdgeCounts

/-!
# The energy of the trial function, pointwise

Step 3 of the proof of `e:general-dirichlet` and `e:general-bracket`: the energy of the trial
function differs from `L² D cubeAvg|∇ū|² + L^{2−d} r^d Σ_y ξ_y·(A_y − D)ξ_y` by at most the tile
errors (Cauchy–Schwarz cross term, quadratic and slope terms in `δ = ∇ū − ξ_y`) and the strip term.
-/

open LatticeProb Matrix

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- **A tile whose face weight is the cube's is the only tile containing the edge**: the face
weights of the tiles containing an edge add up to at most the face weight of the cube, and are
positive. -/
theorem eq_of_mem_edgesOf_tile_of_faceWeight_eq {L r : ℕ} {e : Edge d} {y y' : Fin d → ℕ}
    (hy : y ∈ tileIndex d L r) (hy' : y' ∈ tileIndex d L r)
    (hey : e ∈ edgesOf (tileCorner r y) r) (hey' : e ∈ edgesOf (tileCorner r y') r)
    (hw : faceWeight (tileCorner r y) r e = faceWeight (0 : Site d) L e) : y' = y := by
  classical
  by_contra hne
  have h := sum_tile_faceWeight_le L r e
  have h2 := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun y'' => if e ∈ edgesOf (tileCorner r y'') r then faceWeight (tileCorner r y'') r e
      else 0) (s := {y, y'}) (t := tileIndex d L r)
    (by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hy
      · rw [Finset.mem_singleton.1 hx]
        exact hy')
    (fun i _ _ => by
      split_ifs
      · exact faceWeight_nonneg _ _ _
      · exact le_rfl)
  rw [Finset.sum_pair (Ne.symm hne), if_pos hey, if_pos hey'] at h2
  linarith [faceWeight_pos (tileCorner r y') r e]

/-- **The gradient of the trial function on a tile**: for an edge `e` of a tile `y`,
`∇φ(e) = ∇ū(e) + (∇u_D(□_y)(e) − ξ_{y,j(e)})`: either the slope error vanishes, or the tile is the
only tile containing `e` and its face weight is that of the cube, equal to one. -/
theorem trialFunction_grad_eq_of_mem_tile (L r : ℕ) (ū : Site d → ℝ)
    (uD : (Fin d → ℕ) → Site d → ℝ)
    (hb : ∀ y ∈ tileIndex d L r, ∀ x ∈ vertexBoundary (tileCorner r y) r,
      uD y x = affine (tileSlope ū r y) x) {y : Fin d → ℕ} (hy : y ∈ tileIndex d L r)
    {e : Edge d} (he : e ∈ edgesOf (tileCorner r y) r) :
    trialFunction L r ū uD e.tgt - trialFunction L r ū uD e.src =
      (ū e.tgt - ū e.src) + ((uD y e.tgt - uD y e.src) - tileSlope ū r y e.2) := by
  classical
  have h0 := faceWeight_mul_trialFunction_grad_eq L r ū uD hb e
  have hw : 0 < faceWeight (0 : Site d) L e := faceWeight_pos _ _ _
  by_cases hT : (uD y e.tgt - uD y e.src) - tileSlope ū r y e.2 = 0
  · rw [hT, add_zero]
    have hsum : ∑ y' ∈ tileIndex d L r,
        (if e ∈ edgesOf (tileCorner r y') r then faceWeight (tileCorner r y') r e *
          ((uD y' e.tgt - uD y' e.src) - tileSlope ū r y' e.2) else 0) = 0 := by
      refine Finset.sum_eq_zero fun y' hy' => ?_
      split_ifs with hey'
      · rcases sub_slope_eq_zero_or_faceWeight_eq_one (latticeCube_tile_subset hy')
          (tileSlope ū r y') (uD y') (hb y' hy') hey' with h | h
        · rw [h, mul_zero]
        · have hyy := eq_of_mem_edgesOf_tile_of_faceWeight_eq hy' hy hey' he
            (h.1.trans h.2.symm)
          subst hyy
          rw [hT, mul_zero]
      · rfl
    rw [hsum, add_zero] at h0
    exact mul_left_cancel₀ hw.ne' h0
  · have h1 := (sub_slope_eq_zero_or_faceWeight_eq_one (latticeCube_tile_subset hy)
      (tileSlope ū r y) (uD y) (hb y hy) he).resolve_left hT
    have hsum : ∑ y' ∈ tileIndex d L r,
        (if e ∈ edgesOf (tileCorner r y') r then faceWeight (tileCorner r y') r e *
          ((uD y' e.tgt - uD y' e.src) - tileSlope ū r y' e.2) else 0) =
        faceWeight (tileCorner r y) r e *
          ((uD y e.tgt - uD y e.src) - tileSlope ū r y e.2) := by
      rw [Finset.sum_eq_single y, if_pos he]
      · intro y' hy' hne
        rw [if_neg]
        intro hey'
        exact hne (eq_of_mem_edgesOf_tile_of_faceWeight_eq hy hy' he hey' (h1.1.trans h1.2.symm))
      · intro h
        exact absurd hy h
    rw [hsum, h1.1, h1.2] at h0
    linarith

/-- **The gradient of the trial function on the strip**: where `ρ_e = w_e − Σ_y w_y(e) > 0`, the
trial function has the gradient of `ū` on the edge `e` (an edge of a tile with a tile face weight
equal to the cube's has `ρ_e ≤ 0`). -/
theorem trialFunction_grad_eq_of_pos_strip (L r : ℕ) (ū : Site d → ℝ)
    (uD : (Fin d → ℕ) → Site d → ℝ)
    (hb : ∀ y ∈ tileIndex d L r, ∀ x ∈ vertexBoundary (tileCorner r y) r,
      uD y x = affine (tileSlope ū r y) x) {e : Edge d}
    (hρ : 0 < faceWeight (0 : Site d) L e - ∑ y ∈ tileIndex d L r,
      (if e ∈ edgesOf (tileCorner r y) r then faceWeight (tileCorner r y) r e else 0)) :
    trialFunction L r ū uD e.tgt - trialFunction L r ū uD e.src = ū e.tgt - ū e.src := by
  classical
  by_cases hex : ∃ y ∈ tileIndex d L r, e ∈ edgesOf (tileCorner r y) r
  · obtain ⟨y, hy, he⟩ := hex
    rw [trialFunction_grad_eq_of_mem_tile L r ū uD hb hy he]
    rcases sub_slope_eq_zero_or_faceWeight_eq_one (latticeCube_tile_subset hy)
      (tileSlope ū r y) (uD y) (hb y hy) he with h | h
    · rw [h, add_zero]
    · exfalso
      have hle : faceWeight (tileCorner r y) r e ≤ ∑ y' ∈ tileIndex d L r,
          (if e ∈ edgesOf (tileCorner r y') r then faceWeight (tileCorner r y') r e else 0) := by
        have := Finset.single_le_sum (f := fun y' => if e ∈ edgesOf (tileCorner r y') r then
          faceWeight (tileCorner r y') r e else 0) (s := tileIndex d L r)
          (fun i _ => by
            split_ifs
            · exact faceWeight_nonneg _ _ _
            · exact le_rfl) hy
        simpa [he] using this
      rw [h.2] at hρ
      rw [h.1] at hle
      linarith
  · push Not at hex
    have h0 := faceWeight_mul_trialFunction_grad_eq L r ū uD hb e
    rw [Finset.sum_eq_zero fun y hy => if_neg (hex y hy), add_zero] at h0
    exact mul_left_cancel₀ (faceWeight_pos _ _ _).ne' h0

/-- **The face-weighted sum over the cube splits into the tiles and the strip**: for an edge
function `f`, `Σ_e w_e f(e) = Σ_y Σ_{e ⊂ □_y} w_y(e) f(e) + Σ_e ρ_e f(e)`, with
`ρ_e = w_e − Σ_y w_y(e)`. -/
theorem sum_faceWeight_mul_eq_sum_tile_add_strip (L r : ℕ) (f : Edge d → ℝ) :
    ∑ e ∈ edgesOf (0 : Site d) L, faceWeight 0 L e * f e =
      ∑ y ∈ tileIndex d L r, ∑ e ∈ edgesOf (tileCorner r y) r,
          faceWeight (tileCorner r y) r e * f e +
        ∑ e ∈ edgesOf (0 : Site d) L, (faceWeight 0 L e - ∑ y ∈ tileIndex d L r,
          (if e ∈ edgesOf (tileCorner r y) r then faceWeight (tileCorner r y) r e else 0)) *
            f e := by
  classical
  have hA := sum_edgesOf_sum_tile_ite L r (fun y e => faceWeight (tileCorner r y) r e * f e)
  have hpt : ∀ e, faceWeight 0 L e * f e = (∑ y ∈ tileIndex d L r,
      if e ∈ edgesOf (tileCorner r y) r then faceWeight (tileCorner r y) r e * f e else 0) +
      (faceWeight 0 L e - ∑ y ∈ tileIndex d L r,
        (if e ∈ edgesOf (tileCorner r y) r then faceWeight (tileCorner r y) r e else 0)) *
          f e := by
    intro e
    have h : (∑ y ∈ tileIndex d L r,
        if e ∈ edgesOf (tileCorner r y) r then faceWeight (tileCorner r y) r e * f e else 0) =
        (∑ y ∈ tileIndex d L r,
          if e ∈ edgesOf (tileCorner r y) r then faceWeight (tileCorner r y) r e else 0) *
            f e := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun y _ => by split_ifs <;> simp
    rw [h]
    ring
  rw [Finset.sum_congr rfl fun e _ => hpt e, Finset.sum_add_distrib, hA]

/-- A tile index forces the side length to have a nonzero power, also in dimension zero. -/
theorem natCast_pow_ne_zero_of_mem_tileIndex {L r : ℕ} {y : Fin d → ℕ}
    (hy : y ∈ tileIndex d L r) : (r : ℝ) ^ d ≠ 0 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · obtain ⟨hr, _⟩ := one_le_of_mem_tileIndex hy ⟨0, hd⟩
    have : (0 : ℝ) < r := by exact_mod_cast hr
    positivity

/-- **The squared slope on a tile**: `Σ_{e ⊂ □_y} w_y(e) ξ_{j(e)}² = r^d ξ·ξ`, each of the `d`
directions having total face weight `r^d`. -/
theorem sum_tile_faceWeight_mul_sq_slope_eq {L r : ℕ} {y : Fin d → ℕ}
    (hy : y ∈ tileIndex d L r) (ξ : Fin d → ℝ) :
    ∑ e ∈ edgesOf (tileCorner r y) r, faceWeight (tileCorner r y) r e * ξ e.2 ^ 2 =
      (r : ℝ) ^ d * (ξ ⬝ᵥ ξ) := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hE : IsEmpty (Fin 0) := inferInstance
    rw [Finset.sum_eq_zero fun e _ => (hE.false e.2).elim]
    simp
  · obtain ⟨hr, _⟩ := one_le_of_mem_tileIndex hy ⟨0, hd⟩
    rw [← Finset.sum_fiberwise (edgesOf (tileCorner r y) r) (fun e => e.2)]
    have : ∀ j : Fin d, ∑ e ∈ (edgesOf (tileCorner r y) r).filter (fun e => e.2 = j),
        faceWeight (tileCorner r y) r e * ξ e.2 ^ 2 = (r : ℝ) ^ d * ξ j ^ 2 := by
      intro j
      rw [Finset.sum_congr rfl (g := fun e => faceWeight (tileCorner r y) r e * ξ j ^ 2)
        fun e he => by rw [(Finset.mem_filter.1 he).2],
        ← Finset.sum_mul, sum_faceWeight_eq _ hr]
    rw [Finset.sum_congr rfl fun j _ => this j, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

/-- **The quadratic expansion of the energy on a tile**: with `Σ v c p² = P` (the energy of the
optimizer) and `Σ v ξ² = Q`, the difference `Σ v c (p + δ)² − D Σ v (ξ + δ)² − (P − D Q)` is at
most `2 √P (Σ v c δ²)^{1/2} + Σ v (c + D) δ² + 2 D Σ v |ξ| |δ|` in absolute value
(Cauchy–Schwarz for the cross term `Σ v c p δ`). -/
theorem abs_tile_quadratic_sub_le {ι : Type*} (s : Finset ι) (v c p ξ δ : ι → ℝ) (D P Q : ℝ)
    (hv : ∀ i ∈ s, 0 ≤ v i) (hc : ∀ i ∈ s, 0 ≤ c i) (hD : 0 ≤ D)
    (hP : ∑ i ∈ s, v i * c i * p i ^ 2 = P) (hQ : ∑ i ∈ s, v i * ξ i ^ 2 = Q) :
    |∑ i ∈ s, v i * c i * (p i + δ i) ^ 2 - D * ∑ i ∈ s, v i * (ξ i + δ i) ^ 2 - (P - D * Q)| ≤
      2 * Real.sqrt P * Real.sqrt (∑ i ∈ s, v i * c i * δ i ^ 2) +
        ∑ i ∈ s, v i * (c i + D) * δ i ^ 2 + 2 * D * ∑ i ∈ s, v i * |ξ i| * |δ i| := by
  have hw : ∀ i ∈ s, 0 ≤ v i * c i := fun i hi => mul_nonneg (hv i hi) (hc i hi)
  have hP0 : 0 ≤ P := by
    rw [← hP]
    exact Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  have hY0 : 0 ≤ ∑ i ∈ s, v i * c i * δ i ^ 2 :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  have hW0 : 0 ≤ ∑ i ∈ s, v i * δ i ^ 2 :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hv i hi) (sq_nonneg _)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (v i * c i) * p i)
    (fun i => Real.sqrt (v i * c i) * δ i)
  have h1 : ∀ i ∈ s, Real.sqrt (v i * c i) * p i * (Real.sqrt (v i * c i) * δ i) =
      v i * c i * (p i * δ i) := fun i hi => by
    rw [show Real.sqrt (v i * c i) * p i * (Real.sqrt (v i * c i) * δ i) =
      (Real.sqrt (v i * c i) * Real.sqrt (v i * c i)) * (p i * δ i) by ring,
      Real.mul_self_sqrt (hw i hi)]
  have h2 : ∀ (q : ι → ℝ), ∀ i ∈ s, (Real.sqrt (v i * c i) * q i) ^ 2 = v i * c i * q i ^ 2 :=
    fun q i hi => by rw [mul_pow, Real.sq_sqrt (hw i hi)]
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl (h2 p), Finset.sum_congr rfl (h2 δ), hP]
    at hcs
  have hX : |∑ i ∈ s, v i * c i * (p i * δ i)| ≤
      Real.sqrt P * Real.sqrt (∑ i ∈ s, v i * c i * δ i ^ 2) := by
    rw [← Real.sqrt_mul hP0]
    exact Real.abs_le_sqrt hcs
  have hZ : |∑ i ∈ s, v i * (ξ i * δ i)| ≤ ∑ i ∈ s, v i * |ξ i| * |δ i| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [abs_mul, abs_of_nonneg (hv i hi), mul_assoc, abs_mul]
  have e1 : ∑ i ∈ s, v i * c i * (p i + δ i) ^ 2 = P +
      2 * ∑ i ∈ s, v i * c i * (p i * δ i) + ∑ i ∈ s, v i * c i * δ i ^ 2 := by
    rw [← hP, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∑ i ∈ s, v i * (ξ i + δ i) ^ 2 = Q +
      2 * ∑ i ∈ s, v i * (ξ i * δ i) + ∑ i ∈ s, v i * δ i ^ 2 := by
    rw [← hQ, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e3 : ∑ i ∈ s, v i * (c i + D) * δ i ^ 2 =
      ∑ i ∈ s, v i * c i * δ i ^ 2 + D * ∑ i ∈ s, v i * δ i ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1, e2, e3]
  set X := ∑ i ∈ s, v i * c i * (p i * δ i)
  set Y := ∑ i ∈ s, v i * c i * δ i ^ 2
  set Z := ∑ i ∈ s, v i * (ξ i * δ i)
  set W := ∑ i ∈ s, v i * δ i ^ 2
  set T := ∑ i ∈ s, v i * |ξ i| * |δ i|
  have hDW : 0 ≤ D * W := mul_nonneg hD hW0
  have hDZ : |D * Z| ≤ D * T := by
    rw [abs_mul, abs_of_nonneg hD]
    exact mul_le_mul_of_nonneg_left hZ hD
  obtain ⟨hX1, hX2⟩ := abs_le.1 hX
  obtain ⟨hZ1, hZ2⟩ := abs_le.1 hDZ
  refine abs_le.2 ⟨?_, ?_⟩ <;> linarith

/-- **The trial energy on one tile**: on the edges of tile `y`, `∇φ = ∇u_D + δ` with
`δ = ∇ū − ξ_y` and `ℰ_y(u_D) = ξ_y·A_y ξ_y`, so `Σ w_y c (∇φ)² − D Σ w_y (∇ū)² −
r^d ξ_y·(A_y − D)ξ_y` is at most the tile errors of `abs_tile_quadratic_sub_le`. -/
private theorem abs_tile_trial_energy_sub_le (c : Edge d → ℝ) (hc : ∀ e, 0 < c e) (D : ℝ)
    (hD : 0 ≤ D) (L r : ℕ) (ū : Site d → ℝ) (uN uD : (Fin d → ℕ) → Site d → ℝ)
    (hpair : ∀ y, IsOptimizerPair c (tileCorner r y) r (fun e _ => hc e) (tileSlope ū r y)
      (D • tileSlope ū r y) (uN y) (uD y)) {y : Fin d → ℕ} (hy : y ∈ tileIndex d L r) :
    |∑ e ∈ edgesOf (tileCorner r y) r, faceWeight (tileCorner r y) r e * (c e *
        (trialFunction L r ū uD e.tgt - trialFunction L r ū uD e.src) ^ 2) -
      D * ∑ e ∈ edgesOf (tileCorner r y) r, faceWeight (tileCorner r y) r e *
        (ū e.tgt - ū e.src) ^ 2 -
      (r : ℝ) ^ d * (tileSlope ū r y ⬝ᵥ ((coarseA c (tileCorner r y) r (fun e _ => hc e) -
          D • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ tileSlope ū r y))| ≤
    2 * Real.sqrt ((r : ℝ) ^ d * (tileSlope ū r y ⬝ᵥ
          (coarseA c (tileCorner r y) r (fun e _ => hc e) *ᵥ tileSlope ū r y))) *
        Real.sqrt (∑ e ∈ edgesOf (tileCorner r y) r, faceWeight (tileCorner r y) r e *
          c e * ((ū e.tgt - ū e.src) - tileSlope ū r y e.2) ^ 2) +
      ∑ e ∈ edgesOf (tileCorner r y) r, faceWeight (tileCorner r y) r e * (c e + D) *
        ((ū e.tgt - ū e.src) - tileSlope ū r y e.2) ^ 2 +
      2 * D * ∑ e ∈ edgesOf (tileCorner r y) r, faceWeight (tileCorner r y) r e *
        |tileSlope ū r y e.2| * |(ū e.tgt - ū e.src) - tileSlope ū r y e.2| := by
  classical
  have hb : ∀ y ∈ tileIndex d L r, ∀ x ∈ vertexBoundary (tileCorner r y) r,
      uD y x = affine (tileSlope ū r y) x := fun y _ => (hpair y).2.2.1
  have hr0 := natCast_pow_ne_zero_of_mem_tileIndex hy
  have hP : ∑ e ∈ edgesOf (tileCorner r y) r, faceWeight (tileCorner r y) r e * c e *
      (uD y e.tgt - uD y e.src) ^ 2 = (r : ℝ) ^ d * (tileSlope ū r y ⬝ᵥ
        (coarseA c (tileCorner r y) r (fun e _ => hc e) *ᵥ tileSlope ū r y)) := by
    have h := (hpair y).2.2.2.1
    unfold cubeEnergy at h
    rw [← h]
    field_simp
  have hQ := sum_tile_faceWeight_mul_sq_slope_eq hy (tileSlope ū r y)
  have h := abs_tile_quadratic_sub_le (edgesOf (tileCorner r y) r)
    (fun e => faceWeight (tileCorner r y) r e) c (fun e => uD y e.tgt - uD y e.src)
    (fun e => tileSlope ū r y e.2) (fun e => (ū e.tgt - ū e.src) - tileSlope ū r y e.2) D
    ((r : ℝ) ^ d * (tileSlope ū r y ⬝ᵥ
      (coarseA c (tileCorner r y) r (fun e _ => hc e) *ᵥ tileSlope ū r y)))
    ((r : ℝ) ^ d * (tileSlope ū r y ⬝ᵥ tileSlope ū r y))
    (fun e _ => faceWeight_nonneg _ _ _) (fun e _ => (hc e).le) hD hP hQ
  have e1 : ∑ e ∈ edgesOf (tileCorner r y) r, faceWeight (tileCorner r y) r e * (c e *
        (trialFunction L r ū uD e.tgt - trialFunction L r ū uD e.src) ^ 2) =
      ∑ e ∈ edgesOf (tileCorner r y) r, faceWeight (tileCorner r y) r e * c e *
        ((uD y e.tgt - uD y e.src) + ((ū e.tgt - ū e.src) - tileSlope ū r y e.2)) ^ 2 := by
    refine Finset.sum_congr rfl fun e he => ?_
    rw [trialFunction_grad_eq_of_mem_tile L r ū uD hb hy he]
    ring
  have e2 : ∑ e ∈ edgesOf (tileCorner r y) r, faceWeight (tileCorner r y) r e *
        (ū e.tgt - ū e.src) ^ 2 =
      ∑ e ∈ edgesOf (tileCorner r y) r, faceWeight (tileCorner r y) r e *
        (tileSlope ū r y e.2 + ((ū e.tgt - ū e.src) - tileSlope ū r y e.2)) ^ 2 :=
    Finset.sum_congr rfl fun e _ => by ring
  have e3 : tileSlope ū r y ⬝ᵥ ((coarseA c (tileCorner r y) r (fun e _ => hc e) -
        D • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ tileSlope ū r y) =
      tileSlope ū r y ⬝ᵥ (coarseA c (tileCorner r y) r (fun e _ => hc e) *ᵥ tileSlope ū r y) -
        D * (tileSlope ū r y ⬝ᵥ tileSlope ū r y) := by
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul]
  rw [e1, e2, e3]
  convert h using 3
  ring

/-- **The strip term**: for weights `ρ ≥ 0` and `c, D ≥ 0`,
`|Σ ρ (c − D) g²| ≤ Σ ρ (c + D) g²`. -/
private theorem abs_sum_weight_mul_sub_le {ι : Type*} (s : Finset ι) (ρ c g : ι → ℝ) (D : ℝ)
    (hρ : ∀ i ∈ s, 0 ≤ ρ i) (hc : ∀ i ∈ s, 0 ≤ c i) (hD : 0 ≤ D) :
    |∑ i ∈ s, ρ i * ((c i - D) * g i ^ 2)| ≤ ∑ i ∈ s, ρ i * (c i + D) * g i ^ 2 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [abs_mul, abs_of_nonneg (hρ i hi), abs_mul, abs_of_nonneg (sq_nonneg (g i))]
  have h : |c i - D| ≤ c i + D := abs_le.2 ⟨by linarith [hc i hi], by linarith⟩
  calc ρ i * (|c i - D| * g i ^ 2) ≤ ρ i * ((c i + D) * g i ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (sq_nonneg _)) (hρ i hi)
    _ = ρ i * (c i + D) * g i ^ 2 := by ring

/-- **The energy of the trial function, pointwise** (Step 3 of the proof of
`e:general-dirichlet` and `e:general-bracket`): with
`δ = ∇ū − ξ_y` on the edges of tile `y` and `ρ_e = w_e − Σ_y w_y(e)`,
`|ℰ_L(φ) − L² D cubeAvg|∇ū|² − L^{2−d} r^d Σ_y ξ_y·(A_y − D)ξ_y|` is at most
`L^{2−d}(Σ_y (2 (r^d ξ_y·A_y ξ_y)^{1/2} (Σ_{e⊂□_y} w_y c δ²)^{1/2} + Σ_{e⊂□_y} w_y (c + D) δ²
+ 2D Σ_{e⊂□_y} w_y |ξ_y| |δ|) + Σ_e ρ_e (c + D)(∇ū)²)`: on the tiles `∇φ = ∇u_D + δ` with
`ℰ_y(u_D) = ξ_y·A_y ξ_y`, where `ρ_e > 0` the trial function equals `ū` on the edge, the face
weights split as `w = Σ_y w_y + ρ`, and Cauchy–Schwarz bounds the cross term. -/
theorem abs_trial_energy_sub_le (c : Edge d → ℝ) (hc : ∀ e, 0 < c e) (D : ℝ) (hD : 0 ≤ D)
    (L r : ℕ) (ū : Site d → ℝ) (uN uD : (Fin d → ℕ) → Site d → ℝ)
    (hpair : ∀ y, IsOptimizerPair c (tileCorner r y) r (fun e _ => hc e) (tileSlope ū r y)
      (D • tileSlope ū r y) (uN y) (uD y)) :
    |(L : ℝ) ^ 2 * cubeAvg 0 L (fun e => c e *
          (trialFunction L r ū uD e.tgt - trialFunction L r ū uD e.src) ^ 2) -
        (L : ℝ) ^ 2 * D * cubeAvg 0 L (fun e => (ū e.tgt - ū e.src) ^ 2) -
        (L : ℝ) ^ 2 * ((L : ℝ) ^ d)⁻¹ * (r : ℝ) ^ d * ∑ y ∈ tileIndex d L r,
          tileSlope ū r y ⬝ᵥ ((coarseA c (tileCorner r y) r (fun e _ => hc e) -
            D • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ tileSlope ū r y)| ≤
      (L : ℝ) ^ 2 * ((L : ℝ) ^ d)⁻¹ *
        (∑ y ∈ tileIndex d L r,
            (2 * Real.sqrt ((r : ℝ) ^ d * (tileSlope ū r y ⬝ᵥ
                (coarseA c (tileCorner r y) r (fun e _ => hc e) *ᵥ tileSlope ū r y))) *
              Real.sqrt (∑ e ∈ edgesOf (tileCorner r y) r, faceWeight (tileCorner r y) r e *
                c e * ((ū e.tgt - ū e.src) - tileSlope ū r y e.2) ^ 2) +
            ∑ e ∈ edgesOf (tileCorner r y) r, faceWeight (tileCorner r y) r e * (c e + D) *
              ((ū e.tgt - ū e.src) - tileSlope ū r y e.2) ^ 2 +
            2 * D * ∑ e ∈ edgesOf (tileCorner r y) r, faceWeight (tileCorner r y) r e *
              |tileSlope ū r y e.2| * |(ū e.tgt - ū e.src) - tileSlope ū r y e.2|) +
          ∑ e ∈ edgesOf (0 : Site d) L,
            (faceWeight 0 L e - ∑ y ∈ tileIndex d L r,
              (if e ∈ edgesOf (tileCorner r y) r then faceWeight (tileCorner r y) r e else 0)) *
              (c e + D) * (ū e.tgt - ū e.src) ^ 2) := by
  classical
  have hb : ∀ y ∈ tileIndex d L r, ∀ x ∈ vertexBoundary (tileCorner r y) r,
      uD y x = affine (tileSlope ū r y) x := fun y _ => (hpair y).2.2.1
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Edge d → ℝ, ∀ e, ρ e = faceWeight (0 : Site d) L e -
      ∑ y ∈ tileIndex d L r,
        (if e ∈ edgesOf (tileCorner r y) r then faceWeight (tileCorner r y) r e else 0) :=
    ⟨_, fun e => rfl⟩
  have hρ0 : ∀ e, 0 ≤ ρ e := fun e => by
    rw [hρ]
    exact sub_nonneg.2 (sum_tile_faceWeight_le L r e)
  have hK : 0 ≤ (L : ℝ) ^ 2 * ((L : ℝ) ^ d)⁻¹ := by positivity
  have hS1 := sum_faceWeight_mul_eq_sum_tile_add_strip L r (fun e => c e *
    (trialFunction L r ū uD e.tgt - trialFunction L r ū uD e.src) ^ 2)
  have hS2 := sum_faceWeight_mul_eq_sum_tile_add_strip L r
    (fun e : Edge d => (ū e.tgt - ū e.src) ^ 2)
  beta_reduce at hS1 hS2
  simp only [← hρ] at hS1 hS2 ⊢
  have htile := fun y (hy : y ∈ tileIndex d L r) =>
    abs_tile_trial_energy_sub_le c hc D hD L r ū uN uD hpair hy
  have hstrip : ∑ e ∈ edgesOf (0 : Site d) L, ρ e * (c e *
        (trialFunction L r ū uD e.tgt - trialFunction L r ū uD e.src) ^ 2) =
      ∑ e ∈ edgesOf (0 : Site d) L, ρ e * (c e * (ū e.tgt - ū e.src) ^ 2) := by
    refine Finset.sum_congr rfl fun e _ => ?_
    rcases (hρ0 e).eq_or_lt with h | h
    · rw [← h, zero_mul, zero_mul]
    · rw [trialFunction_grad_eq_of_pos_strip L r ū uD hb (by rw [← hρ]; exact h)]
  have hbound := abs_sum_weight_mul_sub_le (edgesOf (0 : Site d) L) ρ c
    (fun e => ū e.tgt - ū e.src) D (fun e _ => hρ0 e) (fun e _ => (hc e).le) hD
  simp only [cubeAvg]
  set S1 := ∑ e ∈ edgesOf (0 : Site d) L, faceWeight 0 L e * (c e *
    (trialFunction L r ū uD e.tgt - trialFunction L r ū uD e.src) ^ 2) with hS1d
  set S2 := ∑ e ∈ edgesOf (0 : Site d) L, faceWeight 0 L e * (ū e.tgt - ū e.src) ^ 2
    with hS2d
  set SQ := ∑ y ∈ tileIndex d L r,
    tileSlope ū r y ⬝ᵥ ((coarseA c (tileCorner r y) r (fun e _ => hc e) -
      D • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ tileSlope ū r y) with hSQd
  have hsplit : S1 - D * S2 - (r : ℝ) ^ d * SQ =
      ∑ y ∈ tileIndex d L r,
        (∑ e ∈ edgesOf (tileCorner r y) r, faceWeight (tileCorner r y) r e * (c e *
            (trialFunction L r ū uD e.tgt - trialFunction L r ū uD e.src) ^ 2) -
          D * ∑ e ∈ edgesOf (tileCorner r y) r, faceWeight (tileCorner r y) r e *
            (ū e.tgt - ū e.src) ^ 2 -
          (r : ℝ) ^ d * (tileSlope ū r y ⬝ᵥ ((coarseA c (tileCorner r y) r (fun e _ => hc e) -
            D • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ tileSlope ū r y))) +
        ∑ e ∈ edgesOf (0 : Site d) L, ρ e * ((c e - D) * (ū e.tgt - ū e.src) ^ 2) := by
    have h3 : ∑ e ∈ edgesOf (0 : Site d) L, ρ e * ((c e - D) * (ū e.tgt - ū e.src) ^ 2) =
        ∑ e ∈ edgesOf (0 : Site d) L, ρ e * (c e * (ū e.tgt - ū e.src) ^ 2) -
          D * ∑ e ∈ edgesOf (0 : Site d) L, ρ e * (ū e.tgt - ū e.src) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun e _ => by ring
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h3,
      hS1, hS2, hstrip, hSQd]
    ring
  have hz : (L : ℝ) ^ 2 * (((L : ℝ) ^ d)⁻¹ * S1) - (L : ℝ) ^ 2 * D * (((L : ℝ) ^ d)⁻¹ * S2) -
      (L : ℝ) ^ 2 * ((L : ℝ) ^ d)⁻¹ * (r : ℝ) ^ d * SQ =
      (L : ℝ) ^ 2 * ((L : ℝ) ^ d)⁻¹ * (S1 - D * S2 - (r : ℝ) ^ d * SQ) := by ring
  calc _ = (L : ℝ) ^ 2 * ((L : ℝ) ^ d)⁻¹ * |S1 - D * S2 - (r : ℝ) ^ d * SQ| := by
        rw [hz, abs_mul, abs_of_nonneg hK]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by
        rw [hsplit]
        exact (abs_add_le _ _).trans (add_le_add
          ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum htile)) hbound)) hK

end LatticeHC

end
