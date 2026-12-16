import LatticeHC.Support.TwoScale.BracketGap
import LatticeHC.Support.TwoScale.EdgeIdentity

/-!
# The duality gap of the trial pair, pointwise

Step 3 of the proof of `e:general-dirichlet` and `e:general-bracket`: the face-weighted duality gap
of the trial pair is at most `4 L^{−d}` times the sum of the tile errors `L² Σ_y Σ_{e⊂□_y} w_y (c −
D)²(∇ū − ξ_y)²/c`, the tile coarse terms `L² r^d Σ_y (ξ_y·(A_y − D)ξ_y + D² ξ_y·(B_y − D⁻¹)ξ_y)`,
the strip term `L² Σ_e ρ_e (c − D)²(∇ū)²/c` and the Green-flow energy `Σ_e I_e²/(w_e c_e)`: the edge
identity, four squares, Cauchy–Schwarz with `Σ_y w_y ≤ w` (the face weights of the tiles add up to
those of the tiled cube), and the `J` identity on the tiles.
-/

open LatticeProb Matrix

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- The sum of four squares bound `(p + q + r + s)² ≤ 4 (p² + q² + r² + s²)`. -/
theorem sq_add_add_add_le_four_mul (p q r s : ℝ) :
    (p + q + r + s) ^ 2 ≤ 4 * (p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2) := by
  nlinarith [sq_nonneg (p - q), sq_nonneg (p - r), sq_nonneg (p - s), sq_nonneg (q - r),
    sq_nonneg (q - s), sq_nonneg (r - s)]

/-- The four-term bound for one edge. -/
theorem edge_gap_term_le_four_mul {ι : Type*} (s : Finset ι) (a X Y : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i)
    (w c ℓ ρ T I : ℝ) (hw : 0 < w) (hc : 0 < c) (hρ : 0 ≤ ρ) (hwρ : ρ = w - ∑ i ∈ s, a i) :
    (ℓ * ∑ i ∈ s, a i * (X i - c * Y i) + ℓ * ρ * T - I) ^ 2 / (w * c) ≤
      4 * (ℓ ^ 2 * ∑ i ∈ s, a i * X i ^ 2 / c + ℓ ^ 2 * ∑ i ∈ s, a i * c * Y i ^ 2 +
        ℓ ^ 2 * (ρ * T ^ 2 / c) + I ^ 2 / (w * c)) := by
  have hS0 : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg ha
  have hSw : ∑ i ∈ s, a i ≤ w := by linarith
  have hX := sq_sum_mul_le_sum_mul_sum_sq_mul s a X ha
  have hY := sq_sum_mul_le_sum_mul_sum_sq_mul s a Y ha
  have hXn : 0 ≤ ∑ i ∈ s, a i * X i ^ 2 :=
    Finset.sum_nonneg fun i hi => mul_nonneg (ha i hi) (sq_nonneg _)
  have hYn : 0 ≤ ∑ i ∈ s, a i * Y i ^ 2 :=
    Finset.sum_nonneg fun i hi => mul_nonneg (ha i hi) (sq_nonneg _)
  have hsplit : ∑ i ∈ s, a i * (X i - c * Y i) =
      ∑ i ∈ s, a i * X i - c * ∑ i ∈ s, a i * Y i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hcY : ∑ i ∈ s, a i * c * Y i ^ 2 = c * ∑ i ∈ s, a i * Y i ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hXc : ∑ i ∈ s, a i * X i ^ 2 / c = (∑ i ∈ s, a i * X i ^ 2) / c := by
    rw [Finset.sum_div]
  rw [hsplit, hcY, hXc, div_le_iff₀ (mul_pos hw hc)]
  set SX := ∑ i ∈ s, a i * X i
  set SY := ∑ i ∈ s, a i * Y i
  set QX := ∑ i ∈ s, a i * X i ^ 2
  set QY := ∑ i ∈ s, a i * Y i ^ 2
  set S := ∑ i ∈ s, a i
  have h4 := sq_add_add_add_le_four_mul (ℓ * SX) (-(ℓ * c * SY)) (ℓ * ρ * T) (-I)
  have e1 : ℓ * (SX - c * SY) + ℓ * ρ * T - I = ℓ * SX + -(ℓ * c * SY) + ℓ * ρ * T + -I := by ring
  have b1 : (ℓ * SX) ^ 2 ≤ ℓ ^ 2 * w * QX := by
    calc (ℓ * SX) ^ 2 = ℓ ^ 2 * SX ^ 2 := by ring
      _ ≤ ℓ ^ 2 * (S * QX) := mul_le_mul_of_nonneg_left hX (sq_nonneg ℓ)
      _ ≤ ℓ ^ 2 * (w * QX) := by
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg ℓ)
          exact mul_le_mul_of_nonneg_right hSw hXn
      _ = ℓ ^ 2 * w * QX := by ring
  have b2 : (-(ℓ * c * SY)) ^ 2 ≤ ℓ ^ 2 * c ^ 2 * w * QY := by
    calc (-(ℓ * c * SY)) ^ 2 = ℓ ^ 2 * c ^ 2 * SY ^ 2 := by ring
      _ ≤ ℓ ^ 2 * c ^ 2 * (S * QY) := mul_le_mul_of_nonneg_left hY (by positivity)
      _ ≤ ℓ ^ 2 * c ^ 2 * (w * QY) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_right hSw hYn
      _ = ℓ ^ 2 * c ^ 2 * w * QY := by ring
  have b3 : (ℓ * ρ * T) ^ 2 ≤ ℓ ^ 2 * ρ * w * T ^ 2 := by
    have : ρ ^ 2 ≤ ρ * w := by
      have : ρ ≤ w := by linarith
      nlinarith
    calc (ℓ * ρ * T) ^ 2 = ℓ ^ 2 * T ^ 2 * ρ ^ 2 := by ring
      _ ≤ ℓ ^ 2 * T ^ 2 * (ρ * w) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = ℓ ^ 2 * ρ * w * T ^ 2 := by ring
  have hwc : w * c ≠ 0 := (mul_pos hw hc).ne'
  have e2 : (ℓ ^ 2 * (QX / c) + ℓ ^ 2 * (c * QY) + ℓ ^ 2 * (ρ * T ^ 2 / c) +
      I ^ 2 / (w * c)) * (w * c) =
      ℓ ^ 2 * w * QX + ℓ ^ 2 * c ^ 2 * w * QY + ℓ ^ 2 * ρ * w * T ^ 2 + I ^ 2 := by
    field_simp
  have e3 : 4 * (ℓ ^ 2 * (QX / c) + ℓ ^ 2 * (c * QY) + ℓ ^ 2 * (ρ * T ^ 2 / c) +
      I ^ 2 / (w * c)) * (w * c) = 4 * ((ℓ ^ 2 * (QX / c) + ℓ ^ 2 * (c * QY) +
        ℓ ^ 2 * (ρ * T ^ 2 / c) + I ^ 2 / (w * c)) * (w * c)) := by ring
  rw [e3, e2, e1]
  linarith [h4, b1, b2, b3]

/-- A tile index forces `1 ≤ r` and `1 ≤ L / r` in positive dimension. -/
theorem one_le_of_mem_tileIndex {L r : ℕ} {y : Fin d → ℕ} (hy : y ∈ tileIndex d L r) (i : Fin d) :
    1 ≤ r ∧ 1 ≤ L / r := by
  have hyi : y i < L / r := Finset.mem_range.1 (Fintype.mem_piFinset.1 hy i)
  refine ⟨?_, by omega⟩
  by_contra h
  have : r = 0 := by omega
  subst this
  simp at hyi

/-- The face weight of a cube is at least that of a smaller cube at the same corner, on the edges
of the smaller cube. -/
theorem faceWeight_le_of_le {L' L : ℕ} (hLL : L' ≤ L) {e : Edge d}
    (he : e ∈ edgesOf (0 : Site d) L') : faceWeight 0 L' e ≤ faceWeight 0 L e := by
  classical
  have hco := (mem_edgesOf_iff_coord 0 L' e).1 he
  unfold faceWeight
  apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
  unfold faceCount
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  obtain ⟨h1, h2⟩ := hi
  refine ⟨h1, ?_⟩
  rcases h2 with h2 | h2
  · exact Or.inl h2
  · right
    rcases hco i with ⟨h, _⟩ | ⟨_, h3, h4⟩
    · exact absurd h h1
    · simp only [Pi.zero_apply, zero_add] at h2 h3 h4 ⊢
      have : ((L' : ℕ) : ℤ) ≤ L := by exact_mod_cast hLL
      omega

/-- **The tile face weights sum to at most the cube's**: an edge of the cube lies in tiles whose
face weights add up to at most its face weight in the cube (subdivision identity on the cube
`{0, …, r ⌊L/r⌋}^d`). -/
theorem sum_tile_faceWeight_le (L r : ℕ) (e : Edge d) :
    ∑ y ∈ tileIndex d L r,
        (if e ∈ edgesOf (tileCorner r y) r then faceWeight (tileCorner r y) r e else 0) ≤
      faceWeight 0 L e := by
  classical
  by_cases hne : (tileIndex d L r).Nonempty
  · obtain ⟨y₀, hy₀⟩ := hne
    obtain ⟨hr, hN⟩ := one_le_of_mem_tileIndex hy₀ e.2
    have h := sum_weighted_edgesOf_children (0 : Site d) r (L / r) hr hN
      (fun e' => if e' = e then 1 else 0)
    have hcorner : ∀ y : Fin d → ℕ, ((0 : Site d) + fun i => (r : ℤ) * (y i : ℤ)) =
        tileCorner r y := by
      intro y
      funext i
      simp [tileCorner]
    simp only [hcorner, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq'] at h
    have h' : ∑ y ∈ tileIndex d L r,
        (if e ∈ edgesOf (tileCorner r y) r then faceWeight (tileCorner r y) r e else 0) =
        if e ∈ edgesOf (0 : Site d) (r * (L / r)) then faceWeight 0 (r * (L / r)) e else 0 :=
      h.symm
    rw [h']
    split_ifs with hm
    · exact faceWeight_le_of_le (Nat.mul_div_le L r) hm
    · exact faceWeight_nonneg _ _ _
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.sum_empty]
    exact faceWeight_nonneg _ _ _

/-- Swapping the sum over the edges of the cube with the sum over the tiles containing them. -/
theorem sum_edgesOf_sum_tile_ite (L r : ℕ) (G : (Fin d → ℕ) → Edge d → ℝ) :
    ∑ e ∈ edgesOf (0 : Site d) L, ∑ y ∈ tileIndex d L r,
        (if e ∈ edgesOf (tileCorner r y) r then G y e else 0) =
      ∑ y ∈ tileIndex d L r, ∑ e ∈ edgesOf (tileCorner r y) r, G y e := by
  classical
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 (edgesOf_tile_subset hy)]

/-- Twice `J(□, ξ, D ξ) = ½(ξ·Aξ + (Dξ)·B(Dξ)) − ξ·(Dξ)` is `ξ·(A − D)ξ + D² ξ·(B − D⁻¹)ξ`. -/
theorem jValue_slope_form_eq (A B : Matrix (Fin d) (Fin d) ℝ) (D : ℝ) (ξ : Fin d → ℝ) :
    2 * ((ξ ⬝ᵥ (A *ᵥ ξ) + (D • ξ) ⬝ᵥ (B *ᵥ (D • ξ))) / 2 - ξ ⬝ᵥ (D • ξ)) =
      ξ ⬝ᵥ ((A - D • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ ξ) +
        D ^ 2 * (ξ ⬝ᵥ ((B - D⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ ξ)) := by
  have hD : D ^ 2 * D⁻¹ = D := by
    by_cases h : D = 0
    · simp [h]
    · field_simp
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul,
    dotProduct_sub, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  linear_combination (ξ ⬝ᵥ ξ) * hD

/-- **The energy of `u_N − u_D` on a tile**: `Σ_{e ⊂ □_y} w_y(e) c_e (∇(u_N − u_D)(e))²` equals
`r^d ξ_y·(A_y − D)ξ_y + D² ξ_y·(B_y − D⁻¹)ξ_y` (`ℰ(u_N − u_D) = 2 J` for an optimizer pair). -/
theorem tile_energy_eq (c : Edge d → ℝ) (hc : ∀ e, 0 < c e) (D : ℝ) (L r : ℕ)
    (ū : Site d → ℝ) (uN uD : (Fin d → ℕ) → Site d → ℝ)
    (hpair : ∀ y, IsOptimizerPair c (tileCorner r y) r (fun e _ => hc e) (tileSlope ū r y)
      (D • tileSlope ū r y) (uN y) (uD y)) {y : Fin d → ℕ} (hy : y ∈ tileIndex d L r) :
    ∑ e ∈ edgesOf (tileCorner r y) r, faceWeight (tileCorner r y) r e * c e *
        ((uN y e.tgt - uD y e.tgt) - (uN y e.src - uD y e.src)) ^ 2 =
      (r : ℝ) ^ d * (tileSlope ū r y ⬝ᵥ ((coarseA c (tileCorner r y) r (fun e _ => hc e) -
          D • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ tileSlope ū r y) +
        D ^ 2 * (tileSlope ū r y ⬝ᵥ ((coarseB c (tileCorner r y) r (fun e _ => hc e) -
          D⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ tileSlope ū r y))) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hE : IsEmpty (Fin 0) := inferInstance
    rw [Finset.sum_eq_zero fun e _ => (hE.false e.2).elim]
    simp
  · obtain ⟨hr, _⟩ := one_le_of_mem_tileIndex hy ⟨0, hd⟩
    have h1 := (hpair y).cubeEnergy_eq hr
    have h2 := jValue_slope_form_eq (coarseA c (tileCorner r y) r (fun e _ => hc e))
      (coarseB c (tileCorner r y) r (fun e _ => hc e)) D (tileSlope ū r y)
    have hr' : ((r : ℝ) ^ d) ≠ 0 := by positivity
    unfold cubeEnergy at h1
    rw [jValue, h2] at h1
    rw [← h1]
    field_simp

/-- The majorant of the duality gap of the trial pair, the right side of `gap_le_four_mul`:
`4 L^{−d}` times the sum of the tile errors, the tile coarse terms, the strip term and the
Green-flow energy. -/
def gapMajorant (c : Edge d → ℝ) (hc : ∀ e, 0 < c e) (D : ℝ) (L r : ℕ) (ū : Site d → ℝ)
    (I : Edge d → ℝ) : ℝ :=
  4 * ((L : ℝ) ^ d)⁻¹ *
    ((L : ℝ) ^ 2 * ∑ y ∈ tileIndex d L r, ∑ e ∈ edgesOf (tileCorner r y) r,
        faceWeight (tileCorner r y) r e * (c e - D) ^ 2 *
          ((ū e.tgt - ū e.src) - tileSlope ū r y e.2) ^ 2 / c e +
      (L : ℝ) ^ 2 * (r : ℝ) ^ d * ∑ y ∈ tileIndex d L r,
        (tileSlope ū r y ⬝ᵥ ((coarseA c (tileCorner r y) r (fun e _ => hc e) -
            D • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ tileSlope ū r y) +
          D ^ 2 * (tileSlope ū r y ⬝ᵥ ((coarseB c (tileCorner r y) r (fun e _ => hc e) -
            D⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ tileSlope ū r y))) +
      (L : ℝ) ^ 2 * ∑ e ∈ edgesOf (0 : Site d) L,
        (faceWeight 0 L e - ∑ y ∈ tileIndex d L r,
          (if e ∈ edgesOf (tileCorner r y) r then faceWeight (tileCorner r y) r e else 0)) *
          (c e - D) ^ 2 * (ū e.tgt - ū e.src) ^ 2 / c e +
      ∑ e ∈ edgesOf (0 : Site d) L, I e ^ 2 / (faceWeight 0 L e * c e))

/-- **The duality gap on one edge**: for an edge `e` of the cube, the term
`(L w_e c_e ∇φ(e) − J_e)²/(w_e c_e)` of the face-weighted duality gap is at most `4` times the sum
of the tile errors, the energies of `u_N − u_D` on the tiles containing `e`, the strip term and
`I_e²/(w_e c_e)`: the edge identity, then `edge_gap_term_le_four_mul` with the face weights of the
tiles containing `e`. -/
private theorem trial_edge_gap_le (c : Edge d → ℝ) (hc : ∀ e, 0 < c e) (D : ℝ) (L r : ℕ)
    (ū : Site d → ℝ) (uN uD : (Fin d → ℕ) → Site d → ℝ)
    (hpair : ∀ y, IsOptimizerPair c (tileCorner r y) r (fun e _ => hc e) (tileSlope ū r y)
      (D • tileSlope ū r y) (uN y) (uD y))
    (I : Edge d → ℝ) {e : Edge d} (he : e ∈ edgesOf (0 : Site d) L) :
    ((L : ℝ) * faceWeight 0 L e * c e *
          (trialFunction L r ū uD e.tgt - trialFunction L r ū uD e.src) -
        trialFlow c D L r ū uN I e) ^ 2 / (faceWeight 0 L e * c e) ≤
      4 * ((L : ℝ) ^ 2 * ∑ y ∈ tileIndex d L r,
          (if e ∈ edgesOf (tileCorner r y) r then
            faceWeight (tileCorner r y) r e * (c e - D) ^ 2 *
              ((ū e.tgt - ū e.src) - tileSlope ū r y e.2) ^ 2 / c e else 0) +
        (L : ℝ) ^ 2 * ∑ y ∈ tileIndex d L r,
          (if e ∈ edgesOf (tileCorner r y) r then
            faceWeight (tileCorner r y) r e * c e *
              ((uN y e.tgt - uD y e.tgt) - (uN y e.src - uD y e.src)) ^ 2 else 0) +
        (L : ℝ) ^ 2 * ((faceWeight 0 L e - ∑ y ∈ tileIndex d L r,
            (if e ∈ edgesOf (tileCorner r y) r then faceWeight (tileCorner r y) r e else 0)) *
            (c e - D) ^ 2 * (ū e.tgt - ū e.src) ^ 2 / c e) +
        I e ^ 2 / (faceWeight 0 L e * c e)) := by
  classical
  rw [trial_edge_identity c hc D L r ū uN uD hpair I e he]
  have hρ : 0 ≤ faceWeight 0 L e - ∑ y ∈ tileIndex d L r,
      (if e ∈ edgesOf (tileCorner r y) r then faceWeight (tileCorner r y) r e else 0) :=
    sub_nonneg.2 (sum_tile_faceWeight_le L r e)
  have key := edge_gap_term_le_four_mul (tileIndex d L r)
    (fun y => if e ∈ edgesOf (tileCorner r y) r then faceWeight (tileCorner r y) r e else 0)
    (fun y => (c e - D) * ((ū e.tgt - ū e.src) - tileSlope ū r y e.2))
    (fun y => (uN y e.tgt - uD y e.tgt) - (uN y e.src - uD y e.src))
    (fun y _ => by
      split_ifs
      · exact faceWeight_nonneg _ _ _
      · exact le_rfl)
    (faceWeight 0 L e) (c e) L _ ((c e - D) * (ū e.tgt - ū e.src)) (I e)
    (faceWeight_pos _ _ _) (hc e) hρ rfl
  refine le_trans (le_of_eq ?_) (le_trans key (le_of_eq ?_))
  · have h1 : ∑ y ∈ tileIndex d L r,
        (if e ∈ edgesOf (tileCorner r y) r then faceWeight (tileCorner r y) r e *
          ((c e - D) * ((ū e.tgt - ū e.src) - tileSlope ū r y e.2) -
            c e * ((uN y e.tgt - uD y e.tgt) - (uN y e.src - uD y e.src))) else 0) =
        ∑ y ∈ tileIndex d L r,
          (if e ∈ edgesOf (tileCorner r y) r then faceWeight (tileCorner r y) r e else 0) *
            ((c e - D) * ((ū e.tgt - ū e.src) - tileSlope ū r y e.2) -
              c e * ((uN y e.tgt - uD y e.tgt) - (uN y e.src - uD y e.src))) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs <;> simp
    rw [h1]
  · have h2 : ∑ y ∈ tileIndex d L r,
        (if e ∈ edgesOf (tileCorner r y) r then faceWeight (tileCorner r y) r e *
          (c e - D) ^ 2 * ((ū e.tgt - ū e.src) - tileSlope ū r y e.2) ^ 2 / c e else 0) =
        ∑ y ∈ tileIndex d L r,
          (if e ∈ edgesOf (tileCorner r y) r then faceWeight (tileCorner r y) r e else 0) *
            ((c e - D) * ((ū e.tgt - ū e.src) - tileSlope ū r y e.2)) ^ 2 / c e := by
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs <;> ring
    have h3 : ∑ y ∈ tileIndex d L r,
        (if e ∈ edgesOf (tileCorner r y) r then faceWeight (tileCorner r y) r e * c e *
          ((uN y e.tgt - uD y e.tgt) - (uN y e.src - uD y e.src)) ^ 2 else 0) =
        ∑ y ∈ tileIndex d L r,
          (if e ∈ edgesOf (tileCorner r y) r then faceWeight (tileCorner r y) r e else 0) *
            c e * ((uN y e.tgt - uD y e.tgt) - (uN y e.src - uD y e.src)) ^ 2 := by
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs <;> ring
    rw [h2, h3]
    ring

/-- **The duality gap of the trial pair, pointwise** (Step 3 of the proof of
`e:general-dirichlet` and `e:general-bracket`): the face-weighted duality gap
`L^{−d} Σ_e (L w_e c_e ∇φ(e) − J_e)²/(w_e c_e)` is at most `gapMajorant`, that is `4 L^{−d}` times
the sum of
(i) `L² Σ_y Σ_{e ⊂ □_y} w_y(e)(c_e − D)²(∇ū(e) − ξ_{y,e})²/c_e`,
(ii) `L² r^d Σ_y (ξ_y·(A_y − D)ξ_y + D² ξ_y·(B_y − D⁻¹)ξ_y)` (the energies of `u_N − u_D` on the
tiles, by the `J` identity),
(iii) `L² Σ_e ρ_e (c_e − D)²(∇ū(e))²/c_e` with `ρ_e = w_e − Σ_y w_y(e)`, and
(iv) `Σ_e I_e²/(w_e c_e)`
(the edge identity, `(a+b+c+d)² ≤ 4(a²+b²+c²+d²)`, `(Σ_y w_y X_y)² ≤ w Σ_y w_y X_y²` since
`Σ_y w_y ≤ w`, and `ρ² ≤ ρ w`). -/
theorem gap_le_four_mul (c : Edge d → ℝ) (hc : ∀ e, 0 < c e) (D : ℝ) (L r : ℕ)
    (ū : Site d → ℝ) (uN uD : (Fin d → ℕ) → Site d → ℝ)
    (hpair : ∀ y, IsOptimizerPair c (tileCorner r y) r (fun e _ => hc e) (tileSlope ū r y)
      (D • tileSlope ū r y) (uN y) (uD y))
    (I : Edge d → ℝ) :
    ((L : ℝ) ^ d)⁻¹ * ∑ e ∈ edgesOf (0 : Site d) L,
        ((L : ℝ) * faceWeight 0 L e * c e *
            (trialFunction L r ū uD e.tgt - trialFunction L r ū uD e.src) -
          trialFlow c D L r ū uN I e) ^ 2 / (faceWeight 0 L e * c e) ≤
      gapMajorant c hc D L r ū I := by
  classical
  unfold gapMajorant
  have hL0 : 0 ≤ ((L : ℝ) ^ d)⁻¹ := by positivity
  have hA := sum_edgesOf_sum_tile_ite L r (fun y e => faceWeight (tileCorner r y) r e *
    (c e - D) ^ 2 * ((ū e.tgt - ū e.src) - tileSlope ū r y e.2) ^ 2 / c e)
  have hB := sum_edgesOf_sum_tile_ite L r (fun y e => faceWeight (tileCorner r y) r e * c e *
    ((uN y e.tgt - uD y e.tgt) - (uN y e.src - uD y e.src)) ^ 2)
  have hB' : ∑ y ∈ tileIndex d L r, ∑ e ∈ edgesOf (tileCorner r y) r,
      faceWeight (tileCorner r y) r e * c e *
        ((uN y e.tgt - uD y e.tgt) - (uN y e.src - uD y e.src)) ^ 2 =
      (r : ℝ) ^ d * ∑ y ∈ tileIndex d L r,
        (tileSlope ū r y ⬝ᵥ ((coarseA c (tileCorner r y) r (fun e _ => hc e) -
            D • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ tileSlope ū r y) +
          D ^ 2 * (tileSlope ū r y ⬝ᵥ ((coarseB c (tileCorner r y) r (fun e _ => hc e) -
            D⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ tileSlope ū r y))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y hy => tile_energy_eq c hc D L r ū uN uD hpair hy
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e he =>
    trial_edge_gap_le c hc D L r ū uN uD hpair I he) hL0).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hA, hB, hB']
  ring

end LatticeHC

end
