import LatticeHC.Support.TwoScale.EnergyPointwise
import LatticeHC.Support.TwoScale.EnergyTileTerms
import LatticeHC.Support.TwoScale.GapMean

/-!
# The expected energy error of the trial function

Step 3 of the proof of `e:general-dirichlet` and `e:general-bracket`: `E |ℰ_L(φ) − L² D
cubeAvg|∇ū|²| ≤ C (1 + D²) M ((K₁² + K₂²) r/L + K₁² C_r)`, from the pointwise bound, `ξ·A ξ ≤
ℰ_□(ξ·x)`, Cauchy–Schwarz in the environment, the coarse rate, and the tile and strip counts.
The expectation of each term of the pointwise majorant is bounded in `EnergyTileTerms`; this module
splits the expectation of the majorant over its terms, bounds the tile and strip counts, and
proves the bound.
-/

open LatticeProb Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- **Splitting the expected trial energy majorant**: if
`|E| ≤ b (Σ_{y ∈ s} T_y + S) + b R |Q|` with `b, R ≥ 0`, the `T_y, S` measurable, and
`E T_y ≤ B_T`, `E S ≤ B_S`, `E |Q| ≤ B_Q`, then `E |E| ≤ b (#s B_T + B_S) + b R B_Q`. Neither `E`
nor `Q` needs to be measurable. -/
theorem lintegral_ofReal_abs_le_of_majorant {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (E : Ω → ℝ) {b R : ℝ} (hb : 0 ≤ b) (hR : 0 ≤ R) (s : Finset ι)
    (T : ι → Ω → ℝ) (S Q : Ω → ℝ)
    (hpt : ∀ ω, |E ω| ≤ b * (∑ y ∈ s, T y ω + S ω) + b * R * |Q ω|)
    (hTm : ∀ y ∈ s, Measurable (T y)) (hSm : Measurable S) {BT BS BQ : ℝ}
    (hT : ∀ y ∈ s, ∫⁻ ω, ENNReal.ofReal (T y ω) ∂μ ≤ ENNReal.ofReal BT)
    (hS : ∫⁻ ω, ENNReal.ofReal (S ω) ∂μ ≤ ENNReal.ofReal BS)
    (hQ : ∫⁻ ω, ENNReal.ofReal |Q ω| ∂μ ≤ ENNReal.ofReal BQ) (hBT : 0 ≤ BT) (hBS : 0 ≤ BS)
    (hBQ : 0 ≤ BQ) :
    ∫⁻ ω, ENNReal.ofReal |E ω| ∂μ ≤
      ENNReal.ofReal (b * (s.card * BT + BS) + b * R * BQ) := by
  refine (lintegral_ofReal_le_sum_mul_add_of_le μ (Finset.insertNone s) (fun ω => |E ω|)
    (fun ω => |Q ω|) (fun o => o.elim S T) (fun _ => b) (fun o => o.elim BS fun _ => BT) (b * R)
    BQ (fun _ _ => hb) ?_ (mul_nonneg hb hR) hBQ ?_ (fun ω => ?_) ?_ hQ).trans
    (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  · rintro (_ | y) _
    exacts [hBS, hBT]
  · rintro (_ | y) ho
    · exact hSm
    · exact hTm y (Finset.mem_insertNone.1 ho y rfl)
  · refine (hpt ω).trans (le_of_eq ?_)
    simp only [Finset.sum_insertNone, Option.elim, ← Finset.mul_sum]
    ring
  · rintro (_ | y) ho
    · exact hS
    · exact hT y (Finset.mem_insertNone.1 ho y rfl)
  · simp only [Finset.sum_insertNone, Option.elim, Finset.sum_const, nsmul_eq_mul]
    ring

/-- The five pieces of the expected trial energy error add up to at most
`(8 d³ + 2d) (1 + D²) M ((a² + K₂²) t + a² C_r)`, for `0 ≤ t ≤ 1`, `d² ≤ d³` and `1 ≤ M`. -/
theorem trial_energy_sum_le_const_mul {dd M D a K₂ Cr t : ℝ} (hdd : 0 ≤ dd) (hd23 : dd ^ 2 ≤ dd ^ 3)
    (hM : 1 ≤ M) (hD : 0 ≤ D) (hCr : 0 ≤ Cr) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    dd * ((2 * M + 2 * D) * (dd * (a * K₂) * t) + (M + D) * (dd ^ 2 * K₂ ^ 2 * t ^ 2)) +
        (M + D) * dd ^ 2 * a ^ 2 * t + dd * a ^ 2 * Cr ≤
      (8 * dd ^ 3 + 2 * dd) * (1 + D ^ 2) * M * ((a ^ 2 + K₂ ^ 2) * t + a ^ 2 * Cr) := by
  have hM0 : 0 ≤ M := by linarith
  have hP : 1 ≤ (1 + D ^ 2) * M := by nlinarith [sq_nonneg D]
  have hMD : M + D ≤ 2 * ((1 + D ^ 2) * M) := by nlinarith [sq_nonneg (D - 1), sq_nonneg D]
  have h2aK : 2 * (a * K₂) ≤ a ^ 2 + K₂ ^ 2 := by nlinarith [sq_nonneg (a - K₂)]
  have ht2 : t ^ 2 ≤ t := by nlinarith
  set P : ℝ := (1 + D ^ 2) * M with hPdef
  set S : ℝ := a ^ 2 + K₂ ^ 2 with hSdef
  have hP0 : 0 ≤ P := by linarith
  have hS0 : 0 ≤ S := by positivity
  have haS : a ^ 2 ≤ S := by nlinarith [sq_nonneg K₂]
  have hKS : K₂ ^ 2 ≤ S := by nlinarith [sq_nonneg a]
  have hMD0 : 0 ≤ M + D := by linarith
  have hd3 : 0 ≤ dd ^ 3 := by positivity
  have hd2 : 0 ≤ dd ^ 2 := by positivity
  -- the three terms with `t`
  have e1 : dd * ((2 * M + 2 * D) * (dd * (a * K₂) * t)) ≤ (M + D) * t * (dd ^ 2 * S) := by
    have : dd * ((2 * M + 2 * D) * (dd * (a * K₂) * t)) =
        (M + D) * t * (dd ^ 2 * (2 * (a * K₂))) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2aK hd2) (by positivity)
  have e2 : dd * ((M + D) * (dd ^ 2 * K₂ ^ 2 * t ^ 2)) ≤ (M + D) * t * (dd ^ 3 * S) := by
    have : dd * ((M + D) * (dd ^ 2 * K₂ ^ 2 * t ^ 2)) = (M + D) * (dd ^ 3 * K₂ ^ 2) * t ^ 2 := by
      ring
    rw [this]
    calc (M + D) * (dd ^ 3 * K₂ ^ 2) * t ^ 2 ≤ (M + D) * (dd ^ 3 * K₂ ^ 2) * t :=
          mul_le_mul_of_nonneg_left ht2 (by positivity)
      _ = (M + D) * t * (dd ^ 3 * K₂ ^ 2) := by ring
      _ ≤ (M + D) * t * (dd ^ 3 * S) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hKS hd3) (by positivity)
  have e3 : (M + D) * dd ^ 2 * a ^ 2 * t ≤ (M + D) * t * (dd ^ 3 * S) := by
    have : (M + D) * dd ^ 2 * a ^ 2 * t = (M + D) * t * (dd ^ 2 * a ^ 2) := by ring
    rw [this]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc dd ^ 2 * a ^ 2 ≤ dd ^ 3 * a ^ 2 := mul_le_mul_of_nonneg_right hd23 (sq_nonneg a)
      _ ≤ dd ^ 3 * S := mul_le_mul_of_nonneg_left haS hd3
  have e1' : (M + D) * t * (dd ^ 2 * S) ≤ (M + D) * t * (dd ^ 3 * S) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd23 hS0) (by positivity)
  have hu : (M + D) * t ≤ 2 * P * t := mul_le_mul_of_nonneg_right hMD ht0
  have hsum : (M + D) * t * (dd ^ 3 * S) * 3 ≤ 6 * P * (dd ^ 3 * S) * t := by
    have h := mul_le_mul_of_nonneg_right hu (mul_nonneg hd3 hS0)
    nlinarith [h]
  have e4 : dd * a ^ 2 * Cr ≤ 2 * dd * P * (a ^ 2 * Cr) := by
    have h1 : 1 * (dd * (a ^ 2 * Cr)) ≤ P * (dd * (a ^ 2 * Cr)) :=
      mul_le_mul_of_nonneg_right hP (by positivity)
    have h0 : 0 ≤ P * (dd * (a ^ 2 * Cr)) := by positivity
    nlinarith [h1, h0]
  have f1 : 6 * P * (dd ^ 3 * S) * t ≤ 8 * dd ^ 3 * P * (S * t) := by
    have : 0 ≤ P * (dd ^ 3 * (S * t)) := by positivity
    nlinarith [this]
  have f3 : 0 ≤ 8 * dd ^ 3 * P * (a ^ 2 * Cr) := by positivity
  have f4 : 0 ≤ 2 * dd * P * (S * t) := by positivity
  nlinarith [e1, e2, e3, e1', hsum, e4, f1, f3, f4]

/-- The tile, strip and coarse-matrix terms of the expected trial energy error, counted over the
`⌊L/r⌋^d` tiles and the strip, add up to at most
`(8 d³ + 2d) (1 + D²) M ((K₁² + K₂²) r/L + K₁² C_r)`. -/
theorem trial_energy_tile_strip_sum_le_const_mul {d L r : ℕ} (hr : 1 ≤ r) (hrL : r ≤ L)
    {K₁ K₂ M D Cr m κ ε : ℝ} (hM : 1 ≤ M) (hD : 0 ≤ D) (hCr : 0 ≤ Cr) (hK₂ : 0 ≤ K₂)
    (hm : m ^ 2 = M * ((r : ℝ) ^ d * d)) (hκ : κ = |K₁| / L)
    (hε : ε = (d : ℝ) * r * (K₂ / (L : ℝ) ^ 2)) :
    (L : ℝ) ^ 2 * ((L : ℝ) ^ d)⁻¹ * (((L / r : ℕ) : ℝ) ^ d *
        (2 * ((m * κ) * (m * ε)) + (M + D) * (ε ^ 2 * (d * (r : ℝ) ^ d)) +
          2 * D * (κ * ε * (d * (r : ℝ) ^ d))) +
        (M + D) * (κ ^ 2 * ((d : ℝ) ^ 2 * r * (L : ℝ) ^ (d - 1)))) +
      (L : ℝ) ^ 2 * ((L : ℝ) ^ d)⁻¹ * (r : ℝ) ^ d *
        (((L / r : ℕ) : ℝ) ^ d * (d * κ ^ 2) * Cr) ≤
    (8 * (d : ℝ) ^ 3 + 2 * d) * (1 + D ^ 2) * M * ((K₁ ^ 2 + K₂ ^ 2) * r / L + K₁ ^ 2 * Cr) := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hr.trans_lt' Nat.zero_lt_one |>.trans_le hrL
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hrL' : (r : ℝ) ≤ L := by exact_mod_cast hrL
  have hq : ((L / r : ℕ) : ℝ) * r ≤ L := by exact_mod_cast Nat.div_mul_le_self L r
  have hM0 : 0 ≤ M := by linarith
  have hdd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hL0 : (0 : ℝ) < (L : ℝ) ^ d := by positivity
  -- the tile counts
  have hθ : (L : ℝ) ^ 2 * ((L : ℝ) ^ d)⁻¹ * (((L / r : ℕ) : ℝ) ^ d * (r : ℝ) ^ d) ≤
      (L : ℝ) ^ 2 := by
    have h1 : ((L / r : ℕ) : ℝ) ^ d * (r : ℝ) ^ d ≤ (L : ℝ) ^ d := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hq _
    calc (L : ℝ) ^ 2 * ((L : ℝ) ^ d)⁻¹ * (((L / r : ℕ) : ℝ) ^ d * (r : ℝ) ^ d)
        = (L : ℝ) ^ 2 * ((((L / r : ℕ) : ℝ) ^ d * (r : ℝ) ^ d) / (L : ℝ) ^ d) := by
          rw [div_eq_inv_mul]; ring
      _ ≤ (L : ℝ) ^ 2 * 1 := by
          gcongr
          rw [div_le_one hL0]
          exact h1
      _ = (L : ℝ) ^ 2 := mul_one _
  -- the strip count
  have hstrip : (L : ℝ) ^ 2 * ((L : ℝ) ^ d)⁻¹ * ((d : ℝ) ^ 2 * r * (L : ℝ) ^ (d - 1)) ≤
      (d : ℝ) ^ 2 * r * L := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      rw [Nat.add_sub_cancel, pow_succ]
      have : (L : ℝ) ^ d' ≠ 0 := by positivity
      apply le_of_eq
      field_simp
      ring
  have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
  have hε0 : 0 ≤ ε := by rw [hε]; positivity
  have hCore0 : 0 ≤ (d : ℝ) * (2 * M * κ * ε + (M + D) * ε ^ 2 + 2 * D * κ * ε) +
      d * κ ^ 2 * Cr := by positivity
  have hmm : (m * κ) * (m * ε) = M * ((r : ℝ) ^ d * d) * (κ * ε) := by
    rw [← hm]; ring
  have hsplit : (L : ℝ) ^ 2 * ((L : ℝ) ^ d)⁻¹ * (((L / r : ℕ) : ℝ) ^ d *
        (2 * ((m * κ) * (m * ε)) + (M + D) * (ε ^ 2 * (d * (r : ℝ) ^ d)) +
          2 * D * (κ * ε * (d * (r : ℝ) ^ d))) +
        (M + D) * (κ ^ 2 * ((d : ℝ) ^ 2 * r * (L : ℝ) ^ (d - 1)))) +
      (L : ℝ) ^ 2 * ((L : ℝ) ^ d)⁻¹ * (r : ℝ) ^ d *
        (((L / r : ℕ) : ℝ) ^ d * (d * κ ^ 2) * Cr) =
      ((L : ℝ) ^ 2 * ((L : ℝ) ^ d)⁻¹ * (((L / r : ℕ) : ℝ) ^ d * (r : ℝ) ^ d)) *
        ((d : ℝ) * (2 * M * κ * ε + (M + D) * ε ^ 2 + 2 * D * κ * ε) + d * κ ^ 2 * Cr) +
      (M + D) * κ ^ 2 * ((L : ℝ) ^ 2 * ((L : ℝ) ^ d)⁻¹ *
        ((d : ℝ) ^ 2 * r * (L : ℝ) ^ (d - 1))) := by
    rw [hmm]; ring
  rw [hsplit]
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_right hθ hCore0)
    (mul_le_mul_of_nonneg_left hstrip (by positivity))) ?_
  have hd23 : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 3 := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · exact pow_le_pow_right₀ (by exact_mod_cast hd) (by norm_num)
  have ht0 : 0 ≤ (r : ℝ) / L := by positivity
  have ht1 : (r : ℝ) / L ≤ 1 := by rw [div_le_one hLpos]; exact hrL'
  have hcol := trial_energy_sum_le_const_mul (dd := d) (M := M) (D := D) (a := |K₁|) (K₂ := K₂)
    (Cr := Cr) (t := (r : ℝ) / L) hdd hd23 hM hD hCr ht0 ht1
  rw [sq_abs] at hcol
  have e1 : (L : ℝ) ^ 2 * ((d : ℝ) * (2 * M * κ * ε + (M + D) * ε ^ 2 + 2 * D * κ * ε) +
        d * κ ^ 2 * Cr) + (M + D) * κ ^ 2 * ((d : ℝ) ^ 2 * r * L) =
      (d : ℝ) * ((2 * M + 2 * D) * (d * (|K₁| * K₂) * ((r : ℝ) / L)) +
        (M + D) * ((d : ℝ) ^ 2 * K₂ ^ 2 * ((r : ℝ) / L) ^ 2)) +
        (M + D) * (d : ℝ) ^ 2 * K₁ ^ 2 * ((r : ℝ) / L) + d * K₁ ^ 2 * Cr := by
    rw [hκ, hε]
    field_simp
    rw [sq_abs]
    ring
  have e2 : (K₁ ^ 2 + K₂ ^ 2) * ((r : ℝ) / L) = (K₁ ^ 2 + K₂ ^ 2) * r / L := by ring
  rw [e1]
  rw [e2] at hcol
  exact hcol

/-- **The expected energy error of the trial function** (Step 3 of the proof of
`e:general-dirichlet` and `e:general-bracket`): there is `C(d)` such that, for a law with
`E c, E c⁻¹ ≤ M` (`MomentBound … 1`, `M ≥ 1`), `D ≥ 0`, tiles of side `1 ≤ r ≤ L` with coarse
rate `C_r`, a deterministic `ū` with `|∇ū| ≤ K₁/L` on the cube and second differences at most
`K₂/L²`, and Dirichlet optimizers `u_D(ω, y)` of slope `ξ_y` on every tile,
`E |ℰ_L(φ) − L² D cubeAvg|∇ū|²| ≤ C (1 + D²) M ((K₁² + K₂²) r/L + K₁² C_r)`: the pointwise bound
`abs_trial_energy_sub_le`, `ξ_y·A_y ξ_y = ℰ_{□_y}(u_D) ≤ ℰ_{□_y}(ξ_y·x)`, Cauchy–Schwarz in `ω`
for the cross term, and the tile and strip counts. The left side need not be measurable in `ω`
(the optimizers are arbitrary); its lower integral is bounded through a measurable majorant. -/
theorem exists_lintegral_abs_trial_energy_sub_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (c : Ω → Edge d → ℝ) (hc : ∀ ω e, 0 < c ω e), (∀ e, Measurable fun ω => c ω e) →
      ∀ M : ℝ, 1 ≤ M → MomentBound μ c M 1 →
      ∀ (D : ℝ), 0 ≤ D → ∀ (L r : ℕ), 1 ≤ r → r ≤ L → ∀ Cr : ℝ, 0 ≤ Cr →
      (∀ y ∈ tileIndex d L r,
        ∫⁻ ω, ‖coarseA (c ω) (tileCorner r y) r (fun e _ => hc ω e) -
            D • (1 : Matrix (Fin d) (Fin d) ℝ)‖ₑ ∂μ +
          ∫⁻ ω, ‖coarseB (c ω) (tileCorner r y) r (fun e _ => hc ω e) -
            D⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)‖ₑ ∂μ ≤ ENNReal.ofReal Cr) →
      ∀ (ū : Site d → ℝ) (K₁ K₂ : ℝ), 0 ≤ K₂ →
      (∀ e ∈ edgesOf (0 : Site d) L, |ū e.tgt - ū e.src| ≤ K₁ / L) →
      (∀ (x : Site d) (i j : Fin d), x ∈ latticeCube (0 : Site d) L →
        x + unit i ∈ latticeCube (0 : Site d) L → x + unit j ∈ latticeCube (0 : Site d) L →
        x + unit i + unit j ∈ latticeCube (0 : Site d) L →
        |ū (x + unit i + unit j) - ū (x + unit i) - ū (x + unit j) + ū x| ≤ K₂ / (L : ℝ) ^ 2) →
      ∀ (uN uD : Ω → (Fin d → ℕ) → Site d → ℝ),
      (∀ ω y, IsOptimizerPair (c ω) (tileCorner r y) r (fun e _ => hc ω e) (tileSlope ū r y)
        (D • tileSlope ū r y) (uN ω y) (uD ω y)) →
      ∫⁻ ω, ENNReal.ofReal |(L : ℝ) ^ 2 * cubeAvg 0 L (fun e => c ω e *
            (trialFunction L r ū (uD ω) e.tgt - trialFunction L r ū (uD ω) e.src) ^ 2) -
          (L : ℝ) ^ 2 * D * cubeAvg 0 L (fun e => (ū e.tgt - ū e.src) ^ 2)| ∂μ ≤
        ENNReal.ofReal (C * (1 + D ^ 2) * M * ((K₁ ^ 2 + K₂ ^ 2) * r / L + K₁ ^ 2 * Cr)) := by
  refine ⟨8 * (d : ℝ) ^ 3 + 2 * d, by positivity, ?_⟩
  intro Ω _ μ _ c hc hcm M hM hmom D hD L r hr hrL Cr hCr hrate ū K₁ K₂ hK₂ hgrad hsd uN uD hpair
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hM0 : 0 ≤ M := by linarith
  have hb0 : 0 ≤ (L : ℝ) ^ 2 * ((L : ℝ) ^ d)⁻¹ := by positivity
  have hR0 : 0 ≤ (r : ℝ) ^ d := by positivity
  obtain ⟨m, hm0, hm⟩ : ∃ m : ℝ, 0 ≤ m ∧ m ^ 2 = M * ((r : ℝ) ^ d * d) :=
    ⟨Real.sqrt _, Real.sqrt_nonneg _, Real.sq_sqrt (by positivity)⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = |K₁| / L := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = (d : ℝ) * r * (K₂ / (L : ℝ) ^ 2) := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
  have hε0 : 0 ≤ ε := by rw [hε]; positivity
  have hK₁κ : K₁ / L ≤ κ := by
    rw [hκ]
    exact div_le_div_of_nonneg_right (le_abs_self K₁) hLpos.le
  have hρ0 : ∀ e : Edge d, 0 ≤ faceWeight (0 : Site d) L e - ∑ y ∈ tileIndex d L r,
      (if e ∈ edgesOf (tileCorner r y) r then faceWeight (tileCorner r y) r e else 0) :=
    fun e => sub_nonneg.2 (sum_tile_faceWeight_le L r e)
  have hδ : ∀ y ∈ tileIndex d L r, ∀ e ∈ edgesOf (tileCorner r y) r,
      |(ū e.tgt - ū e.src) - tileSlope ū r y e.2| ≤ ε := fun y hy e he => by
    rw [hε]
    exact abs_grad_sub_tileSlope_le L r ū (K₂ / (L : ℝ) ^ 2) (by positivity) hsd y hy e he
  have hξ : ∀ y ∈ tileIndex d L r, ∀ j : Fin d, |tileSlope ū r y j| ≤ κ := fun y hy j =>
    (hgrad _ (tileCorner_edge_mem_edgesOf hy j)).trans hK₁κ
  have hξξ : ∀ y ∈ tileIndex d L r, tileSlope ū r y ⬝ᵥ tileSlope ū r y ≤ d * κ ^ 2 := by
    intro y hy
    calc tileSlope ū r y ⬝ᵥ tileSlope ū r y
        = ∑ j, tileSlope ū r y j * tileSlope ū r y j := rfl
      _ ≤ ∑ _j : Fin d, κ ^ 2 := Finset.sum_le_sum fun j _ => by
          have h := hξ y hy j
          have h0 := abs_nonneg (tileSlope ū r y j)
          rw [← abs_mul_abs_self, sq]
          exact mul_self_le_mul_self h0 h
      _ = d * κ ^ 2 := by simp
  refine le_trans (lintegral_ofReal_abs_le_of_majorant μ _ hb0 hR0 (tileIndex d L r) _ _ _
    (fun ω => abs_trial_energy_sub_le_majorant (c ω) (hc ω) D hD L r ū (uN ω) (uD ω)
      (hpair ω)) ?hTm ?hSm ?hT ?hS ?hQ
    (BT := 2 * ((m * κ) * (m * ε)) + (M + D) * (ε ^ 2 * (d * (r : ℝ) ^ d)) +
      2 * D * (κ * ε * (d * (r : ℝ) ^ d)))
    (BS := (M + D) * (κ ^ 2 * ((d : ℝ) ^ 2 * r * (L : ℝ) ^ (d - 1))))
    (BQ := ((tileIndex d L r).card : ℝ) * (d * κ ^ 2) * Cr) ?hBT ?hBS ?hBQ) ?_
  case hTm =>
    exact fun y _ => measurable_tile_term c hcm D _ _ _ _
  case hSm =>
    exact Finset.measurable_sum _ fun e _ =>
      (measurable_const.mul ((hcm e).add_const D)).mul measurable_const
  case hT =>
    intro y hy
    exact lintegral_ofReal_tile_term_le μ hM0 c hc hcm hmom hD (edgesOf (tileCorner r y) r)
      (fun e => faceWeight (tileCorner r y) r e) (fun e => tileSlope ū r y e.2)
      (fun e => (ū e.tgt - ū e.src) - tileSlope ū r y e.2) (fun e => faceWeight_nonneg _ _ _)
      (A := (r : ℝ) ^ d * (d * κ ^ 2)) (W := d * (r : ℝ) ^ d) hκ0 hε0
      (fun e _ => hξ y hy e.2) (hδ y hy)
      ((sum_tile_faceWeight_mul_sq_slope_eq hy _).le.trans
        (mul_le_mul_of_nonneg_left (hξξ y hy) hR0))
      (sum_edgesOf_faceWeight_eq _ hr).le (mul_nonneg hm0 hκ0) (mul_nonneg hm0 hε0)
      (le_of_eq (by rw [mul_pow, hm]; ring)) (le_of_eq (by rw [mul_pow, hm]; ring))
  case hS =>
    exact lintegral_ofReal_strip_term_le μ hM0 c hc hcm hmom hD (edgesOf (0 : Site d) L)
      (fun e => faceWeight (0 : Site d) L e - ∑ y ∈ tileIndex d L r,
        (if e ∈ edgesOf (tileCorner r y) r then faceWeight (tileCorner r y) r e else 0))
      (fun e => ū e.tgt - ū e.src) hρ0
      (fun e he => (hgrad e he).trans hK₁κ) (tile_weights_and_strip L r hr hrL).2
  case hQ =>
    have h1 : Continuous fun P : (Fin d → Fin d → ℝ) × (Fin d → Fin d → ℝ) =>
        (Matrix.of P.1 : Matrix (Fin d) (Fin d) ℝ) := continuous_fst
    have hPm : ∀ y ∈ tileIndex d L r, Measurable fun ω =>
        ‖coarseA (c ω) (tileCorner r y) r (fun e _ => hc ω e) -
          D • (1 : Matrix (Fin d) (Fin d) ℝ)‖ₑ := fun y _ =>
      measurable_comp_coarse_pair hcm hc (tileCorner r y) r
        (G := fun P => ‖(Matrix.of P.1 : Matrix (Fin d) (Fin d) ℝ) -
          D • (1 : Matrix (Fin d) (Fin d) ℝ)‖ₑ) ((h1.sub continuous_const).enorm.measurable)
    exact lintegral_ofReal_abs_sum_quadratic_le μ (tileIndex d L r) (tileSlope ū r)
      (fun y ω => coarseA (c ω) (tileCorner r y) r (fun e _ => hc ω e) -
        D • (1 : Matrix (Fin d) (Fin d) ℝ)) (d * κ ^ 2) Cr (by positivity) hξξ hPm
      (fun y hy => le_self_add.trans (hrate y hy))
  case hBT => positivity
  case hBS => positivity
  case hBQ => positivity
  refine ENNReal.ofReal_le_ofReal ?_
  rw [card_tileIndex, Nat.cast_pow]
  exact trial_energy_tile_strip_sum_le_const_mul hr hrL hM hD hCr hK₂ hm hκ hε

end LatticeHC

end
