import LatticeHC.Support.TwoScale.CorrectorSource
import LatticeHC.Support.TwoScale.GapMean
import LatticeHC.Support.TwoScale.TileMajorant

/-!
# The weighted distance between the trial function and the homogenized solution

Steps 3 and 4 of the proof of `e:general-dirichlet` and
`e:general-bracket`: `E L^{−d} Σ_{x ∈ box} m (φ − ū)² ≤ C M^{2d} K₁² (r/L)²`, from the disjoint
tile interiors, the local corrector inequality on each tile and moments of order `2d`. The bounds
on a single tile through its measurable majorant are in `TileMajorant`; this module adds the
disjointness of the tile interiors, the final arithmetic and the sum over the tiles.
-/

open LatticeProb MeasureTheory

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- Interiors of distinct tiles are disjoint: a vertex of tile `y` off its vertex boundary and
a vertex of tile `y'` off its vertex boundary, if equal, force `y = y'`. -/
private theorem tile_index_eq_of_mem_interiors {r : ℕ} {y y' : Fin d → ℕ} {x : Site d}
    (hx : x ∈ latticeCube (tileCorner r y) r) (hxb : x ∉ vertexBoundary (tileCorner r y) r)
    (hx' : x ∈ latticeCube (tileCorner r y') r) (hxb' : x ∉ vertexBoundary (tileCorner r y') r) :
    y = y' := by
  funext i
  obtain ⟨h1, h2⟩ := unit_neighbours_mem_latticeCube hx hxb i
  obtain ⟨h1', h2'⟩ := unit_neighbours_mem_latticeCube hx' hxb' i
  have a1 := ((mem_latticeCube_iff_coord _ _ _).1 h1 i).2
  have a2 := ((mem_latticeCube_iff_coord _ _ _).1 h2 i).1
  have b1 := ((mem_latticeCube_iff_coord _ _ _).1 h1' i).2
  have b2 := ((mem_latticeCube_iff_coord _ _ _).1 h2' i).1
  simp only [tileCorner, Pi.add_apply, Pi.sub_apply, unit, Pi.single_eq_same] at a1 a2 b1 b2
  push_cast at a1 a2 b1 b2
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have : (r : ℤ) * (y i + 1) ≤ r * y' i := by
      have : ((y i + 1 : ℕ) : ℤ) ≤ y' i := by exact_mod_cast hlt
      push_cast at this
      exact mul_le_mul_of_nonneg_left this (Nat.cast_nonneg r)
    nlinarith
  · have : (r : ℤ) * (y' i + 1) ≤ r * y i := by
      have : ((y' i + 1 : ℕ) : ℤ) ≤ y i := by exact_mod_cast hlt
      push_cast at this
      exact mul_le_mul_of_nonneg_left this (Nat.cast_nonneg r)
    nlinarith

/-- The square of a finite sum with at most one nonzero summand is the sum of the squares. -/
private theorem sq_sum_eq_sum_sq_of_unique_nonzero {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h : ∀ i ∈ s, ∀ j ∈ s, f i ≠ 0 → f j ≠ 0 → i = j) :
    (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, f i ^ 2 := by
  classical
  by_cases hex : ∃ i ∈ s, f i ≠ 0
  · obtain ⟨i₀, hi₀, hf₀⟩ := hex
    have hz : ∀ j ∈ s, j ≠ i₀ → f j = 0 := fun j hj hne => by
      by_contra hfj
      exact hne (h j hj i₀ hi₀ hfj hf₀)
    rw [Finset.sum_eq_single_of_mem i₀ hi₀ hz,
      Finset.sum_eq_single_of_mem i₀ hi₀ fun j hj hne => by rw [hz j hj hne]; ring]
  · have hex' : ∀ i ∈ s, f i = 0 := fun i hi => by
      by_contra hne
      exact hex ⟨i, hi, hne⟩
    rw [Finset.sum_eq_zero hex', Finset.sum_eq_zero fun i hi => by rw [hex' i hi]; ring]
    ring

/-- **The weighted square sum of the trial function minus `ū` is bounded by the sum over tiles**:
`φ − ū = Σ_y h_y` with `h_y = u_D − ξ_y·x` supported on tile `y` and vanishing on its vertex
boundary, the interiors of the tiles being disjoint, so `(φ − ū)² = Σ_y h_y²`. -/
private theorem sum_openBox_mul_sq_trial_sub_le_sum_tiles (c : Edge d → ℝ) (hc : ∀ e, 0 < c e)
    (m : Site d → ℝ) (hm : ∀ x, 0 ≤ m x) (D : ℝ) (L r : ℕ) (ū : Site d → ℝ)
    (uN uD : (Fin d → ℕ) → Site d → ℝ)
    (hpair : ∀ y, IsOptimizerPair c (tileCorner r y) r (fun e _ => hc e) (tileSlope ū r y)
      (D • tileSlope ū r y) (uN y) (uD y)) :
    ∑ x ∈ openBox d L, m x * (trialFunction L r ū uD x - ū x) ^ 2 ≤
      ∑ y ∈ tileIndex d L r, ∑ x ∈ latticeCube (tileCorner r y) r,
        m x * (uD y x - affine (tileSlope ū r y) x) ^ 2 := by
  classical
  have e1 : ∀ x, m x * (trialFunction L r ū uD x - ū x) ^ 2 =
      ∑ y ∈ tileIndex d L r, if x ∈ latticeCube (tileCorner r y) r then
        m x * (uD y x - affine (tileSlope ū r y) x) ^ 2 else 0 := fun x => by
    unfold trialFunction
    rw [add_sub_cancel_left, sq_sum_eq_sum_sq_of_unique_nonzero, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs <;> simp
    · intro y _ y' _ hy hy'
      have hxy : x ∈ latticeCube (tileCorner r y) r ∧
          uD y x - affine (tileSlope ū r y) x ≠ 0 := by
        by_contra hcon
        exact hy (by split_ifs with h1
                     · by_contra h2
                       exact hcon ⟨h1, h2⟩
                     · rfl)
      have hxy' : x ∈ latticeCube (tileCorner r y') r ∧
          uD y' x - affine (tileSlope ū r y') x ≠ 0 := by
        by_contra hcon
        exact hy' (by split_ifs with h1
                      · by_contra h2
                        exact hcon ⟨h1, h2⟩
                      · rfl)
      refine tile_index_eq_of_mem_interiors hxy.1 (fun hb => hxy.2 ?_) hxy'.1
        (fun hb => hxy'.2 ?_)
      · rw [(hpair y).2.2.1 x hb, sub_self]
      · rw [(hpair y').2.2.1 x hb, sub_self]
  simp only [e1]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [Finset.sum_ite_mem]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
    fun x _ _ => mul_nonneg (hm x) (sq_nonneg _)

/-- Five nonnegative factors multiplied in `ℝ≥0∞` through `ofReal`, in the shape of the final
bound. -/
private theorem ofReal_mul_ofReal_mul_ofReal_mul_eq {a b k n q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hk : 0 ≤ k) (hn : 0 ≤ n) :
    ENNReal.ofReal a * (ENNReal.ofReal b * ENNReal.ofReal k * (ENNReal.ofReal n *
      ENNReal.ofReal q)) = ENNReal.ofReal (a * (b * k * (n * q))) := by
  rw [ENNReal.ofReal_mul ha, ENNReal.ofReal_mul (mul_nonneg hb hk), ENNReal.ofReal_mul hb,
    ENNReal.ofReal_mul hn]

/-- **The final arithmetic**: `L^{−d} (r+1)^d (C₀ r² (K₁/L)²) ⌊L/r⌋^d (C₁ N) ≤ 2^d C₀ C₁ N K₁²
(r/L)²`, as `(r + 1)^d ≤ 2^d r^d` and `⌊L/r⌋^d r^d ≤ L^d`. -/
private theorem trial_distance_term_le_mul {L r : ℕ} (hr : 1 ≤ r) (hrL : r ≤ L)
    {C₀ C₁ N K₁ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hN : 0 ≤ N) :
    ((L : ℝ) ^ d)⁻¹ * (((r : ℝ) + 1) ^ d * (C₀ * (r : ℝ) ^ 2 * (K₁ / L) ^ 2) *
        (((L / r : ℕ) : ℝ) ^ d * (C₁ * N))) ≤
      2 ^ d * C₀ * C₁ * N * K₁ ^ 2 * ((r : ℝ) / L) ^ 2 := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hr.trans hrL
  have hq : ((L / r : ℕ) : ℝ) * r ≤ L := by exact_mod_cast Nat.div_mul_le_self L r
  have h1 : ((r : ℝ) + 1) ^ d ≤ 2 ^ d * (r : ℝ) ^ d := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) d
  have h2 : ((L / r : ℕ) : ℝ) ^ d * (r : ℝ) ^ d ≤ (L : ℝ) ^ d := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hq d
  have hLd : (0 : ℝ) < (L : ℝ) ^ d := by positivity
  have h3 : ((r : ℝ) + 1) ^ d * ((L / r : ℕ) : ℝ) ^ d ≤ 2 ^ d * (L : ℝ) ^ d := by
    calc ((r : ℝ) + 1) ^ d * ((L / r : ℕ) : ℝ) ^ d
        ≤ (2 ^ d * (r : ℝ) ^ d) * ((L / r : ℕ) : ℝ) ^ d := by gcongr
      _ = 2 ^ d * (((L / r : ℕ) : ℝ) ^ d * (r : ℝ) ^ d) := by ring
      _ ≤ 2 ^ d * (L : ℝ) ^ d := by gcongr
  have hK : 0 ≤ C₀ * C₁ * N * (r : ℝ) ^ 2 * (K₁ / L) ^ 2 := by positivity
  calc ((L : ℝ) ^ d)⁻¹ * (((r : ℝ) + 1) ^ d * (C₀ * (r : ℝ) ^ 2 * (K₁ / L) ^ 2) *
        (((L / r : ℕ) : ℝ) ^ d * (C₁ * N)))
      = ((L : ℝ) ^ d)⁻¹ * (((r : ℝ) + 1) ^ d * ((L / r : ℕ) : ℝ) ^ d) *
          (C₀ * C₁ * N * (r : ℝ) ^ 2 * (K₁ / L) ^ 2) := by ring
    _ ≤ ((L : ℝ) ^ d)⁻¹ * (2 ^ d * (L : ℝ) ^ d) *
          (C₀ * C₁ * N * (r : ℝ) ^ 2 * (K₁ / L) ^ 2) := by gcongr
    _ = _ := by field_simp

/-- **The weighted distance between the trial function and the homogenized solution** (Steps 3
and 4 of the proof of `e:general-dirichlet` and `e:general-bracket`): there is `C(d)` such that,
for a law with `E c^{±2d} ≤ M^{2d}` and
`E m^{2d} ≤ M^{2d}` (`M ≥ 1`), `m ≥ 0`, tiles of side `1 ≤ r ≤ L`, a deterministic `ū` with
`|∇ū| ≤ K₁/L` on the cube and Dirichlet optimizers `u_D(ω, y)` of slope `ξ_y`,
`E ‖φ − ū‖²_{L,m} = E L^{−d} Σ_{x ∈ box} m (φ − ū)² ≤ C M^{2d} K₁² (r/L)²`: `φ − ū = Σ_y h_y`
with `h_y = u_D − ξ_y·x` supported in the interior of tile `y` (interiors are disjoint), the local
corrector inequality on each tile with `ℰ_□(h_y) ≤ ℰ_□(ξ_y·x) ≤ |ξ_y|² ê_y`,
`a b ê ≤ (a³ + b³ + ê³)/3`, and moments of order `2d`. -/
theorem exists_lintegral_trial_distance_le (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (c : Ω → Edge d → ℝ) (hc : ∀ ω e, 0 < c ω e), (∀ e, Measurable fun ω => c ω e) →
      ∀ (m : Ω → Site d → ℝ), (∀ ω x, 0 ≤ m ω x) → (∀ x, Measurable fun ω => m ω x) →
      ∀ M : ℝ, 1 ≤ M → MomentBound μ c M (2 * d) →
      (∀ x, ∫⁻ ω, ENNReal.ofReal (m ω x) ^ (2 * d : ℝ) ∂μ ≤ ENNReal.ofReal M ^ (2 * d : ℝ)) →
      ∀ (D : ℝ) (L r : ℕ), 1 ≤ r → r ≤ L → ∀ (ū : Site d → ℝ) (K₁ : ℝ),
      (∀ e ∈ edgesOf (0 : Site d) L, |ū e.tgt - ū e.src| ≤ K₁ / L) →
      ∀ (uN uD : Ω → (Fin d → ℕ) → Site d → ℝ),
      (∀ ω y, IsOptimizerPair (c ω) (tileCorner r y) r (fun e _ => hc ω e) (tileSlope ū r y)
        (D • tileSlope ū r y) (uN ω y) (uD ω y)) →
      ∫⁻ ω, ENNReal.ofReal (((L : ℝ) ^ d)⁻¹ * ∑ x ∈ openBox d L,
          m ω x * (trialFunction L r ū (uD ω) x - ū x) ^ 2) ∂μ ≤
        ENNReal.ofReal (C * M ^ (2 * d) * K₁ ^ 2 * ((r : ℝ) / L) ^ 2) := by
  obtain ⟨C₀, hC₀, hC₀'⟩ := exists_ofReal_sum_mul_sq_le_card_mul_tileMajorant hd
  obtain ⟨C₁, hC₁, hC₁'⟩ := exists_lintegral_tileMajorant_le hd
  refine ⟨2 ^ d * C₀ * C₁, by positivity, ?_⟩
  intro Ω _ μ _ c hc hcm m hm0 hmm M hM hmom hm D L r hr hrL ū K₁ hū uN uD hpair
  have hM0 : 0 ≤ M := by linarith
  have hL1 : 1 ≤ L := hr.trans hrL
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL1
  have hLd : (0 : ℝ) < (L : ℝ) ^ d := by positivity
  -- the slopes of the tiles are bounded by `K₁ / L`
  have hslope : ∀ y ∈ tileIndex d L r, ∀ j, tileSlope ū r y j ^ 2 ≤ (K₁ / L) ^ 2 := by
    intro y hy j
    have h := hū _ (tileCorner_edge_mem_edgesOf hy j)
    have e : tileSlope ū r y j = ū (Edge.tgt (tileCorner r y, j)) -
        ū (Edge.src (tileCorner r y, j)) := rfl
    rw [e]
    exact sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2
  have hcard : ∀ y : Fin d → ℕ, ((latticeCube (tileCorner r y) r).card : ENNReal) =
      ENNReal.ofReal (((r : ℝ) + 1) ^ d) := fun y => by
    rw [latticeCube, card_qbox, ENNReal.ofReal_pow (by positivity)]
    push_cast
    rw [ENNReal.ofReal_add (by positivity) zero_le_one]
    simp
  -- the pointwise bound in the environment
  have hpt : ∀ ω, ENNReal.ofReal (((L : ℝ) ^ d)⁻¹ * ∑ x ∈ openBox d L,
        m ω x * (trialFunction L r ū (uD ω) x - ū x) ^ 2) ≤
      ENNReal.ofReal (((L : ℝ) ^ d)⁻¹) * (ENNReal.ofReal (((r : ℝ) + 1) ^ d) *
        ENNReal.ofReal (C₀ * (r : ℝ) ^ 2 * (K₁ / L) ^ 2) *
        ∑ y ∈ tileIndex d L r, tileMajorant (c ω) (m ω) (tileCorner r y) r) := by
    intro ω
    have h1 := sum_openBox_mul_sq_trial_sub_le_sum_tiles (c ω) (hc ω) (m ω) (hm0 ω) D L r ū
      (uN ω) (uD ω) (hpair ω)
    rw [ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_right ?_ _
    calc ENNReal.ofReal (∑ x ∈ openBox d L, m ω x * (trialFunction L r ū (uD ω) x - ū x) ^ 2)
        ≤ ENNReal.ofReal (∑ y ∈ tileIndex d L r, ∑ x ∈ latticeCube (tileCorner r y) r,
            m ω x * (uD ω y x - affine (tileSlope ū r y) x) ^ 2) := ENNReal.ofReal_le_ofReal h1
      _ = ∑ y ∈ tileIndex d L r, ENNReal.ofReal (∑ x ∈ latticeCube (tileCorner r y) r,
            m ω x * (uD ω y x - affine (tileSlope ū r y) x) ^ 2) :=
          ENNReal.ofReal_sum_of_nonneg fun y _ => Finset.sum_nonneg fun x _ =>
            mul_nonneg (hm0 ω x) (sq_nonneg _)
      _ ≤ ∑ y ∈ tileIndex d L r, (ENNReal.ofReal (((r : ℝ) + 1) ^ d) *
            ENNReal.ofReal (C₀ * (r : ℝ) ^ 2 * (K₁ / L) ^ 2) *
              tileMajorant (c ω) (m ω) (tileCorner r y) r) := by
          refine Finset.sum_le_sum fun y hy => ?_
          rw [mul_assoc, ← hcard y]
          exact hC₀' (c ω) (hc ω) (m ω) (hm0 ω) (tileCorner r y) r hr
            (fun x => uD ω y x - affine (tileSlope ū r y) x) (tileSlope ū r y) ((K₁ / L) ^ 2)
            (fun x hx => by rw [(hpair ω y).2.2.1 x hx, sub_self])
            (cubeEnergy_sub_affine_le (hc ω) (hpair ω y)) (hslope y hy)
      _ = _ := by rw [← Finset.mul_sum]
  have hΦ : ∀ y ∈ tileIndex d L r,
      Measurable fun ω => tileMajorant (c ω) (m ω) (tileCorner r y) r := fun y _ =>
    measurable_tileMajorant c hcm m hmm _ _
  have hκ : ENNReal.ofReal (((r : ℝ) + 1) ^ d) *
      ENNReal.ofReal (C₀ * (r : ℝ) ^ 2 * (K₁ / L) ^ 2) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hnum : ((tileIndex d L r).card : ENNReal) =
      ENNReal.ofReal (((L / r : ℕ) : ℝ) ^ d) := by
    rw [card_tileIndex, ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    push_cast
    rfl
  calc ∫⁻ ω, ENNReal.ofReal (((L : ℝ) ^ d)⁻¹ * ∑ x ∈ openBox d L,
          m ω x * (trialFunction L r ū (uD ω) x - ū x) ^ 2) ∂μ
      ≤ ∫⁻ ω, ENNReal.ofReal (((L : ℝ) ^ d)⁻¹) * (ENNReal.ofReal (((r : ℝ) + 1) ^ d) *
          ENNReal.ofReal (C₀ * (r : ℝ) ^ 2 * (K₁ / L) ^ 2) *
          ∑ y ∈ tileIndex d L r, tileMajorant (c ω) (m ω) (tileCorner r y) r) ∂μ :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (((L : ℝ) ^ d)⁻¹) * (ENNReal.ofReal (((r : ℝ) + 1) ^ d) *
          ENNReal.ofReal (C₀ * (r : ℝ) ^ 2 * (K₁ / L) ^ 2) *
          ∑ y ∈ tileIndex d L r, ∫⁻ ω, tileMajorant (c ω) (m ω) (tileCorner r y) r ∂μ) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ hκ,
          lintegral_finsetSum _ hΦ]
    _ ≤ ENNReal.ofReal (((L : ℝ) ^ d)⁻¹) * (ENNReal.ofReal (((r : ℝ) + 1) ^ d) *
          ENNReal.ofReal (C₀ * (r : ℝ) ^ 2 * (K₁ / L) ^ 2) *
          ∑ _y ∈ tileIndex d L r, ENNReal.ofReal (C₁ * M ^ (2 * d))) := by
        gcongr with y hy
        exact hC₁' μ c hc hcm m hmm M hM hmom hm _ r hr
    _ = ENNReal.ofReal (((L : ℝ) ^ d)⁻¹ * (((r : ℝ) + 1) ^ d *
          (C₀ * (r : ℝ) ^ 2 * (K₁ / L) ^ 2) * (((L / r : ℕ) : ℝ) ^ d * (C₁ * M ^ (2 * d))))) := by
        rw [Finset.sum_const, nsmul_eq_mul, hnum]
        exact ofReal_mul_ofReal_mul_ofReal_mul_eq (by positivity) (by positivity)
          (by positivity) (by positivity)
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have := trial_distance_term_le_mul (d := d) hr hrL (K₁ := K₁) hC₀ hC₁
          (pow_nonneg hM0 (2 * d))
        calc _ ≤ 2 ^ d * C₀ * C₁ * M ^ (2 * d) * K₁ ^ 2 * ((r : ℝ) / L) ^ 2 := this
          _ = _ := by ring

end LatticeHC

end
