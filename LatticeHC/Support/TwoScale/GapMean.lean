import LatticeHC.Support.TwoScale.EdgeCounts
import LatticeHC.Support.TwoScale.GapPointwise
import LatticeHC.Support.TwoScale.GreenEnergy
import LatticeHC.Support.TwoScale.MomentTerms
import LatticeHC.Support.TwoScale.TileCoarseMean

/-!
# The expected duality gap of the trial pair

Step 3 of the proof of `e:general-dirichlet` and `e:general-bracket`: the measurable majorant
`gapMajorant` of the duality gap of the trial pair has expectation at most `C(1 + D²)M³((K₁² + K₂²)
r/L + K₁² C_r + B²/L)`, when `|∇ū| ≤ K₁/L`, the second differences of `ū` are at most `K₂/L²`, the
tiles have coarse rate `C_r`, and the Green flow comes from `(m − 1)F` with `|F| ≤ B`.
-/

open LatticeProb Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- For `1 ≤ d`, `1 ≤ r ≤ L`, `0 ≤ M`, `W = d ⌊L/r⌋^d r^d` and `S ≤ d² r L^{d−1}`,
`L^{−d} · 2M(1 + D²) L² ((d r K₂/L²)² W + (K₁/L)² S) ≤ 2d³ M(1 + D²)(K₁² + K₂²) r/L`. -/
theorem gap_tile_strip_error_le_mul_div {d L r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r) (hrL : r ≤ L)
    {K₁ K₂ M D W S : ℝ} (hM : 0 ≤ M) (hW : W = d * ((L / r : ℕ) : ℝ) ^ d * (r : ℝ) ^ d)
    (hS : S ≤ (d : ℝ) ^ 2 * r * (L : ℝ) ^ (d - 1)) :
    ((L : ℝ) ^ d)⁻¹ * (2 * M * (1 + D ^ 2) * (L : ℝ) ^ 2 *
      (((d : ℝ) * r * (K₂ / (L : ℝ) ^ 2)) ^ 2 * W + (K₁ / L) ^ 2 * S)) ≤
      2 * (d : ℝ) ^ 3 * M * (1 + D ^ 2) * ((K₁ ^ 2 + K₂ ^ 2) * r / L) := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hr.trans_lt' Nat.zero_lt_one |>.trans_le hrL
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  have hq : ((L / r : ℕ) : ℝ) * r ≤ L := by exact_mod_cast Nat.div_mul_le_self L r
  have hqr : ((L / r : ℕ) : ℝ) ^ (d' + 1) * (r : ℝ) ^ (d' + 1) ≤ (L : ℝ) ^ (d' + 1) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hq _
  subst hW
  simp only [Nat.add_sub_cancel] at hS
  have hrL' : (r : ℝ) ≤ L := by exact_mod_cast hrL
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hd0 : (0 : ℝ) ≤ ((d' + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hP : (0 : ℝ) < (L : ℝ) ^ d' := by positivity
  have hLd : (L : ℝ) ^ (d' + 1) = (L : ℝ) ^ d' * L := pow_succ _ _
  set P : ℝ := (L : ℝ) ^ d' with hPdef
  set d1 : ℝ := ((d' + 1 : ℕ) : ℝ) with hd1
  have hd1' : 1 ≤ d1 := by rw [hd1]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le d')
  calc ((L : ℝ) ^ (d' + 1))⁻¹ * (2 * M * (1 + D ^ 2) * (L : ℝ) ^ 2 *
        ((d1 * r * (K₂ / (L : ℝ) ^ 2)) ^ 2 *
            (d1 * ((L / r : ℕ) : ℝ) ^ (d' + 1) * (r : ℝ) ^ (d' + 1)) +
          (K₁ / L) ^ 2 * S))
      ≤ ((L : ℝ) ^ (d' + 1))⁻¹ * (2 * M * (1 + D ^ 2) * (L : ℝ) ^ 2 *
        ((d1 * r * (K₂ / (L : ℝ) ^ 2)) ^ 2 * (d1 * (P * L)) +
          (K₁ / L) ^ 2 * (d1 ^ 2 * r * P))) := by
        have h1 : d1 * ((L / r : ℕ) : ℝ) ^ (d' + 1) * (r : ℝ) ^ (d' + 1) ≤ d1 * (P * L) := by
          rw [mul_assoc, ← hLd]
          exact mul_le_mul_of_nonneg_left hqr hd0
        gcongr
    _ = 2 * M * (1 + D ^ 2) *
          (d1 ^ 3 * r ^ 2 * K₂ ^ 2 / (L : ℝ) ^ 2 + d1 ^ 2 * r * K₁ ^ 2 / L) := by
        rw [hLd]
        field_simp
    _ ≤ _ := by
        set t : ℝ := (r : ℝ) / L with ht
        have ht0 : 0 ≤ t := by positivity
        have ht1 : t ≤ 1 := by rw [ht, div_le_one hLpos]; exact hrL'
        have e1 : d1 ^ 3 * r ^ 2 * K₂ ^ 2 / (L : ℝ) ^ 2 = d1 ^ 3 * K₂ ^ 2 * t ^ 2 := by
          rw [ht]; field_simp
        have e2 : d1 ^ 2 * r * K₁ ^ 2 / L = d1 ^ 2 * K₁ ^ 2 * t := by
          rw [ht]; field_simp
        have e3 : (K₁ ^ 2 + K₂ ^ 2) * r / L = (K₁ ^ 2 + K₂ ^ 2) * t := by
          rw [ht]; field_simp
        rw [e1, e2, e3]
        have h2 : t ^ 2 ≤ t := by nlinarith
        have h3 : d1 ^ 2 ≤ d1 ^ 3 := by nlinarith [sq_nonneg d1]
        have hK1 : 0 ≤ K₁ ^ 2 := sq_nonneg K₁
        have hK2 : 0 ≤ K₂ ^ 2 := sq_nonneg K₂
        have hD : 0 ≤ 1 + D ^ 2 := by positivity
        have h4 : d1 ^ 3 * K₂ ^ 2 * t ^ 2 + d1 ^ 2 * K₁ ^ 2 * t ≤
            d1 ^ 3 * ((K₁ ^ 2 + K₂ ^ 2) * t) := by
          have a1 : d1 ^ 3 * K₂ ^ 2 * t ^ 2 ≤ d1 ^ 3 * K₂ ^ 2 * t :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
          have a2 : d1 ^ 2 * K₁ ^ 2 * t ≤ d1 ^ 3 * K₁ ^ 2 * t := by gcongr
          nlinarith
        calc 2 * M * (1 + D ^ 2) * (d1 ^ 3 * K₂ ^ 2 * t ^ 2 + d1 ^ 2 * K₁ ^ 2 * t)
            ≤ 2 * M * (1 + D ^ 2) * (d1 ^ 3 * ((K₁ ^ 2 + K₂ ^ 2) * t)) := by gcongr
          _ = _ := by ring

/-- For `1 ≤ r ≤ L` and `0 ≤ Cr`,
`L^{−d} (L² r^d) (⌊L/r⌋^d · d (K₁/L)² (1 + D²) Cr) ≤ d K₁² (1 + D²) Cr`, since `⌊L/r⌋ r ≤ L`. -/
theorem gap_coarse_term_le {d L r : ℕ} (hr : 1 ≤ r) (hrL : r ≤ L) {K₁ D Cr : ℝ}
    (hCr : 0 ≤ Cr) :
    ((L : ℝ) ^ d)⁻¹ * ((L : ℝ) ^ 2 * (r : ℝ) ^ d) *
      (((L / r : ℕ) : ℝ) ^ d * (d * (K₁ / L) ^ 2) * (1 + D ^ 2) * Cr) ≤
      d * K₁ ^ 2 * (1 + D ^ 2) * Cr := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hr.trans_lt' Nat.zero_lt_one |>.trans_le hrL
  have hq : ((L / r : ℕ) : ℝ) * r ≤ L := by exact_mod_cast Nat.div_mul_le_self L r
  have hu : ((L / r : ℕ) : ℝ) ^ d * (r : ℝ) ^ d / (L : ℝ) ^ d ≤ 1 := by
    rw [div_le_one (by positivity), ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hq _
  have hc : 0 ≤ (d : ℝ) * K₁ ^ 2 * (1 + D ^ 2) * Cr := by positivity
  calc ((L : ℝ) ^ d)⁻¹ * ((L : ℝ) ^ 2 * (r : ℝ) ^ d) *
        (((L / r : ℕ) : ℝ) ^ d * (d * (K₁ / L) ^ 2) * (1 + D ^ 2) * Cr)
      = (((L / r : ℕ) : ℝ) ^ d * (r : ℝ) ^ d / (L : ℝ) ^ d) *
          ((d : ℝ) * K₁ ^ 2 * (1 + D ^ 2) * Cr) := by
        field_simp
    _ ≤ 1 * ((d : ℝ) * K₁ ^ 2 * (1 + D ^ 2) * Cr) := mul_le_mul_of_nonneg_right hu hc
    _ = _ := one_mul _

/-- For `0 ≤ d`, `0 ≤ Cg`, `1 ≤ M`, `0 ≤ Cr`, `0 < L` and `0 ≤ r`,
`4 (2d³ M(1 + D²)((K₁² + K₂²) r/L) + Cg M³ B²/L + d K₁² (1 + D²) Cr)`
is at most `(8d³ + 4d + 4Cg)(1 + D²) M³ ((K₁² + K₂²) r/L + K₁² Cr + B²/L)`. -/
theorem gap_mean_sum_le_const_mul_pow_three {d Cg M D K₁ K₂ B Cr r L : ℝ} (hd : 0 ≤ d)
    (hCg : 0 ≤ Cg) (hM : 1 ≤ M) (hCr : 0 ≤ Cr) (hL : 0 < L) (hr : 0 ≤ r) :
    4 * (2 * d ^ 3 * M * (1 + D ^ 2) * ((K₁ ^ 2 + K₂ ^ 2) * r / L) +
      Cg * M ^ 3 * B ^ 2 / L + d * K₁ ^ 2 * (1 + D ^ 2) * Cr) ≤
      (8 * d ^ 3 + 4 * d + 4 * Cg) * (1 + D ^ 2) * M ^ 3 *
        ((K₁ ^ 2 + K₂ ^ 2) * r / L + K₁ ^ 2 * Cr + B ^ 2 / L) := by
  have hX : 0 ≤ (K₁ ^ 2 + K₂ ^ 2) * r / L := by positivity
  have hY : 0 ≤ K₁ ^ 2 * Cr := by positivity
  have hZ : 0 ≤ B ^ 2 / L := by positivity
  have hP : 1 ≤ 1 + D ^ 2 := by nlinarith [sq_nonneg D]
  have hN : M ≤ M ^ 3 := by nlinarith [sq_nonneg M]
  have hM0 : 0 ≤ M := by linarith
  have e1 : Cg * M ^ 3 * B ^ 2 / L = Cg * M ^ 3 * (B ^ 2 / L) := by ring
  have e2 : d * K₁ ^ 2 * (1 + D ^ 2) * Cr = d * (1 + D ^ 2) * (K₁ ^ 2 * Cr) := by ring
  rw [e1, e2]
  generalize (K₁ ^ 2 + K₂ ^ 2) * r / L = X at *
  generalize K₁ ^ 2 * Cr = Y at *
  generalize B ^ 2 / L = Z at *
  generalize 1 + D ^ 2 = P at *
  have hP0 : 0 ≤ P := by linarith
  have hN1 : 1 ≤ M ^ 3 := hM.trans hN
  have hN0 : 0 ≤ M ^ 3 := by linarith
  generalize M ^ 3 = N at *
  have h1 : 2 * d ^ 3 * M * P * X ≤ 2 * d ^ 3 * N * P * X := by gcongr
  have h2 : Cg * N * Z ≤ Cg * N * P * Z := by
    have : Cg * N * Z * 1 ≤ Cg * N * Z * P := mul_le_mul_of_nonneg_left hP (by positivity)
    nlinarith
  have h3 : d * P * Y ≤ d * P * N * Y := by
    have : d * P * Y * 1 ≤ d * P * Y * N := mul_le_mul_of_nonneg_left hN1 (by positivity)
    nlinarith
  have h4 : 0 ≤ P * N * (8 * d ^ 3 * (Y + Z) + 4 * d * (X + Z) + 4 * Cg * (X + Y)) := by
    positivity
  nlinarith

/-- **Splitting a four-term integral**: the integral of `ofReal (4 b (T₁ + T₂ + T₃ + T₄))` is at
most `4` times the sum of the integrals of `ofReal (b (T₁ + T₃))`, `ofReal (b T₄)` and
`ofReal (b T₂)`, provided the first two integrands are measurable (the third is only bounded above,
so it needs no measurability). -/
theorem lintegral_ofReal_four_mul_sum_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {b : ℝ}
    (T₁ T₂ T₃ T₄ : Ω → ℝ)
    (h₁₃ : Measurable fun ω => ENNReal.ofReal (b * (T₁ ω + T₃ ω)))
    (h₄ : Measurable fun ω => ENNReal.ofReal (b * T₄ ω)) :
    ∫⁻ ω, ENNReal.ofReal (4 * b * (T₁ ω + T₂ ω + T₃ ω + T₄ ω)) ∂μ ≤
      ENNReal.ofReal 4 * (∫⁻ ω, ENNReal.ofReal (b * (T₁ ω + T₃ ω)) ∂μ +
        ∫⁻ ω, ENNReal.ofReal (b * T₄ ω) ∂μ + ∫⁻ ω, ENNReal.ofReal (b * T₂ ω) ∂μ) := by
  have hpt : ∀ ω, ENNReal.ofReal (4 * b * (T₁ ω + T₂ ω + T₃ ω + T₄ ω)) ≤
      ENNReal.ofReal 4 * (ENNReal.ofReal (b * (T₁ ω + T₃ ω)) + ENNReal.ofReal (b * T₄ ω) +
        ENNReal.ofReal (b * T₂ ω)) := fun ω => by
    rw [mul_assoc, ENNReal.ofReal_mul (by norm_num)]
    refine mul_le_mul_right ?_ _
    calc ENNReal.ofReal (b * (T₁ ω + T₂ ω + T₃ ω + T₄ ω))
        = ENNReal.ofReal (b * (T₁ ω + T₃ ω) + b * T₄ ω + b * T₂ ω) := by
          congr 1
          ring
      _ ≤ ENNReal.ofReal (b * (T₁ ω + T₃ ω) + b * T₄ ω) + ENNReal.ofReal (b * T₂ ω) :=
          ENNReal.ofReal_add_le
      _ ≤ _ := by
          gcongr
          exact ENNReal.ofReal_add_le
  calc ∫⁻ ω, ENNReal.ofReal (4 * b * (T₁ ω + T₂ ω + T₃ ω + T₄ ω)) ∂μ
      ≤ ∫⁻ ω, ENNReal.ofReal 4 * (ENNReal.ofReal (b * (T₁ ω + T₃ ω)) +
          ENNReal.ofReal (b * T₄ ω) + ENNReal.ofReal (b * T₂ ω)) ∂μ := lintegral_mono hpt
    _ = _ := by
        have h₁₃₄ : Measurable fun ω => ENNReal.ofReal (b * (T₁ ω + T₃ ω)) +
            ENNReal.ofReal (b * T₄ ω) := h₁₃.add h₄
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left h₁₃₄,
          lintegral_add_left h₁₃]

/-- The edge from the corner of a tile in direction `j` is an edge of the cube. -/
theorem tileCorner_edge_mem_edgesOf {L r : ℕ} {y : Fin d → ℕ} (hy : y ∈ tileIndex d L r)
    (j : Fin d) : ((tileCorner r y, j) : Edge d) ∈ edgesOf (0 : Site d) L := by
  rw [mem_edgesOf_iff_coord]
  intro i
  have hyi : y i < L / r := Finset.mem_range.1 (Fintype.mem_piFinset.1 hy i)
  have hr : 1 ≤ r := (one_le_of_mem_tileIndex hy i).1
  have h1 : r * (y i + 1) ≤ L := (Nat.mul_le_mul_left r hyi).trans (Nat.mul_div_le L r)
  have h2 : r * y i + r ≤ L := by
    rw [mul_add_one] at h1
    exact h1
  have h3 : ((r * y i : ℕ) : ℤ) + 1 ≤ 0 + L := by
    have : r * y i + 1 ≤ L := by omega
    omega
  by_cases hij : i = j
  · left
    exact ⟨hij, by simp only [tileCorner, Pi.zero_apply]; positivity,
      by simpa [tileCorner] using h3⟩
  · right
    refine ⟨hij, by simp only [tileCorner, Pi.zero_apply]; positivity, ?_⟩
    simp only [tileCorner, Pi.zero_apply]
    omega

/-- Two nested nonnegative constant factors come out of `∫⁻ ofReal`. -/
theorem lintegral_ofReal_mul_mul {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (f : Ω → ℝ) :
    ∫⁻ ω, ENNReal.ofReal (b * (a * f ω)) ∂μ =
      ENNReal.ofReal (b * a) * ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ := by
  simp_rw [← mul_assoc, ENNReal.ofReal_mul (mul_nonneg hb ha)]
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- **The expected duality gap of the trial pair** (Step 3 of the proof of
`e:general-dirichlet` and `e:general-bracket`): there is `C(d)` such that,
for a law with `E c^{±1}, E c^{±2}` controlled by `M ≥ 1` (`MomentBound … 1` and `… 2`), weights
satisfying the second bound of (H3), tiles of side
`2 ≤ r ≤ L` whose coarse matrices satisfy `E‖A_y − D‖ + E‖B_y − D⁻¹‖ ≤ C_r`, a deterministic `ū`
with `|∇ū| ≤ K₁/L` on the cube and second differences at most `K₂/L²`, and a source `F` with
`|F| ≤ B`, the majorant of the gap with `I = greenFlow L ((m − 1)F)` has expectation at most
`C (1 + D²) M³ ((K₁² + K₂²) r/L + K₁² C_r + B²/L)`. -/
theorem exists_lintegral_gapMajorant_le (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (c : Ω → Edge d → ℝ) (hc : ∀ ω e, 0 < c ω e), (∀ e, Measurable fun ω => c ω e) →
      ∀ (m : Ω → Site d → ℝ), (∀ x, Measurable fun ω => m ω x) → ∀ M : ℝ, 1 ≤ M →
      MomentBound μ c M 1 → MomentBound μ c M 2 →
      (∀ (U : Finset (Site d)) (a : Site d → ℝ), (∀ x, x ∉ U → a x = 0) →
        eLpNorm (fun ω => ∑ x ∈ U, a x * (m ω x - 1)) 4 μ ≤
          ENNReal.ofReal (M * Real.sqrt (kernelForm U a))) →
      ∀ (D : ℝ) (L r : ℕ), 2 ≤ r → r ≤ L → ∀ Cr : ℝ, 0 ≤ Cr →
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
      ∀ (F : Site d → ℝ) (B : ℝ), 0 ≤ B → (∀ x, |F x| ≤ B) →
      ∫⁻ ω, ENNReal.ofReal (gapMajorant (c ω) (hc ω) D L r ū
          (greenFlow L (fun x => (m ω x - 1) * F x))) ∂μ ≤
        ENNReal.ofReal (C * (1 + D ^ 2) * M ^ 3 *
          ((K₁ ^ 2 + K₂ ^ 2) * r / L + K₁ ^ 2 * Cr + B ^ 2 / L)) := by
  obtain ⟨Cg, hCg, hg⟩ := exists_lintegral_greenFlow_energy_le hd
  refine ⟨8 * (d : ℝ) ^ 3 + 4 * d + 4 * Cg, by positivity, ?_⟩
  intro Ω _ μ _ c hc hcm m hm M hM hmom1 hmom2 hH3 D L r hr hrL Cr hCr hrate ū K₁ K₂ hK₂
    hgrad hsd F B hB hF
  have hr1 : 1 ≤ r := by omega
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hM0 : 0 ≤ M := by linarith
  have hd1 : 1 ≤ d := by omega
  have hb : 0 ≤ ((L : ℝ) ^ d)⁻¹ := by positivity
  -- the tile weights and the strip
  obtain ⟨hW, hS⟩ := tile_weights_and_strip (d := d) L r hr1 hrL
  -- the tile errors and the strip
  have hε₁ : ∀ y ∈ tileIndex d L r, ∀ e ∈ edgesOf (tileCorner r y) r,
      |(ū e.tgt - ū e.src) - tileSlope ū r y e.2| ≤ (d : ℝ) * r * (K₂ / (L : ℝ) ^ 2) :=
    fun y hy e he =>
      abs_grad_sub_tileSlope_le L r ū (K₂ / (L : ℝ) ^ 2) (by positivity) hsd y hy e he
  have hA := lintegral_tile_error_and_strip_le μ hM0 c hc hcm hmom1 D L r ū (tileSlope ū r)
    (fun y e => faceWeight (tileCorner r y) r e)
    (fun e => faceWeight 0 L e - ∑ y ∈ tileIndex d L r,
      (if e ∈ edgesOf (tileCorner r y) r then faceWeight (tileCorner r y) r e else 0))
    (fun y e => faceWeight_nonneg _ _ _) (fun e => sub_nonneg.2 (sum_tile_faceWeight_le L r e))
    ((d : ℝ) * r * (K₂ / (L : ℝ) ^ 2)) (K₁ / L) hε₁ hgrad
  -- the tile coarse terms
  have hξ : ∀ y ∈ tileIndex d L r,
      tileSlope ū r y ⬝ᵥ tileSlope ū r y ≤ (d : ℝ) * (K₁ / L) ^ 2 := by
    intro y hy
    have hj : ∀ j : Fin d, |tileSlope ū r y j| ≤ K₁ / L := fun j =>
      hgrad _ (tileCorner_edge_mem_edgesOf hy j)
    calc tileSlope ū r y ⬝ᵥ tileSlope ū r y
        = ∑ j, tileSlope ū r y j * tileSlope ū r y j := rfl
      _ ≤ ∑ _j : Fin d, (K₁ / (L : ℝ)) ^ 2 := Finset.sum_le_sum fun j _ => by
          have h := hj j
          have h0 := abs_nonneg (tileSlope ū r y j)
          rw [← abs_mul_abs_self, sq]
          exact mul_self_le_mul_self h0 h
      _ = (d : ℝ) * (K₁ / L) ^ 2 := by simp
  have hB' := lintegral_tile_coarse_term_le μ c hc hcm D L r (tileSlope ū r)
    ((d : ℝ) * (K₁ / L) ^ 2) Cr (by positivity) hξ hrate
  -- the Green flow energy
  have hC := hg μ c hc hcm m hm M hM hmom2 hH3 L F B hB hF
  -- measurability of the two integrands that are added exactly
  have h₁₃ : Measurable fun ω => ENNReal.ofReal (((L : ℝ) ^ d)⁻¹ *
      ((L : ℝ) ^ 2 * ∑ y ∈ tileIndex d L r, ∑ e ∈ edgesOf (tileCorner r y) r,
        faceWeight (tileCorner r y) r e * (c ω e - D) ^ 2 *
          ((ū e.tgt - ū e.src) - tileSlope ū r y e.2) ^ 2 / c ω e +
        (L : ℝ) ^ 2 * ∑ e ∈ edgesOf (0 : Site d) L,
          (faceWeight 0 L e - ∑ y ∈ tileIndex d L r,
            (if e ∈ edgesOf (tileCorner r y) r then faceWeight (tileCorner r y) r e else 0)) *
            (c ω e - D) ^ 2 * (ū e.tgt - ū e.src) ^ 2 / c ω e)) := by
    refine ENNReal.measurable_ofReal.comp (measurable_const.mul
      ((measurable_const.mul (Finset.measurable_sum _ fun y _ =>
        Finset.measurable_sum _ fun e _ => ?_)).add
        (measurable_const.mul (Finset.measurable_sum _ fun e _ => ?_))))
    · exact ((measurable_const.mul (((hcm e).sub_const D).pow_const 2)).mul
        measurable_const).div (hcm e)
    · exact ((measurable_const.mul (((hcm e).sub_const D).pow_const 2)).mul
        measurable_const).div (hcm e)
  have h₄ : Measurable fun ω => ENNReal.ofReal (((L : ℝ) ^ d)⁻¹ *
      ∑ e ∈ edgesOf (0 : Site d) L,
        greenFlow L (fun x => (m ω x - 1) * F x) e ^ 2 / (faceWeight 0 L e * c ω e)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul (Finset.measurable_sum _ fun e he =>
      ((measurable_greenFlow_apply hm L F he).pow_const 2).div
        (measurable_const.mul (hcm e))))
  have hsplit := lintegral_ofReal_four_mul_sum_le μ (b := ((L : ℝ) ^ d)⁻¹)
    (fun ω => (L : ℝ) ^ 2 * ∑ y ∈ tileIndex d L r, ∑ e ∈ edgesOf (tileCorner r y) r,
        faceWeight (tileCorner r y) r e * (c ω e - D) ^ 2 *
          ((ū e.tgt - ū e.src) - tileSlope ū r y e.2) ^ 2 / c ω e)
    (fun ω => (L : ℝ) ^ 2 * (r : ℝ) ^ d * ∑ y ∈ tileIndex d L r,
        (tileSlope ū r y ⬝ᵥ ((coarseA (c ω) (tileCorner r y) r (fun e _ => hc ω e) -
            D • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ tileSlope ū r y) +
          D ^ 2 * (tileSlope ū r y ⬝ᵥ ((coarseB (c ω) (tileCorner r y) r (fun e _ => hc ω e) -
            D⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ tileSlope ū r y))))
    (fun ω => (L : ℝ) ^ 2 * ∑ e ∈ edgesOf (0 : Site d) L,
        (faceWeight 0 L e - ∑ y ∈ tileIndex d L r,
          (if e ∈ edgesOf (tileCorner r y) r then faceWeight (tileCorner r y) r e else 0)) *
          (c ω e - D) ^ 2 * (ū e.tgt - ū e.src) ^ 2 / c ω e)
    (fun ω => ∑ e ∈ edgesOf (0 : Site d) L,
        greenFlow L (fun x => (m ω x - 1) * F x) e ^ 2 / (faceWeight 0 L e * c ω e))
    h₁₃ h₄
  have hx0 : 0 ≤ 2 * (d : ℝ) ^ 3 * M * (1 + D ^ 2) * ((K₁ ^ 2 + K₂ ^ 2) * r / L) := by
    positivity
  have hy0 : 0 ≤ Cg * M ^ 3 * B ^ 2 / L := by positivity
  have hz0 : 0 ≤ (d : ℝ) * K₁ ^ 2 * (1 + D ^ 2) * Cr := by positivity
  refine le_trans hsplit (le_trans (mul_le_mul_right (add_le_add (add_le_add
    (?_ : _ ≤ ENNReal.ofReal (2 * (d : ℝ) ^ 3 * M * (1 + D ^ 2) * ((K₁ ^ 2 + K₂ ^ 2) * r / L)))
    hC) (?_ : _ ≤ ENNReal.ofReal ((d : ℝ) * K₁ ^ 2 * (1 + D ^ 2) * Cr))) _) ?_)
  · rw [lintegral_congr fun ω => ENNReal.ofReal_mul hb,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine le_trans (mul_le_mul_right hA _) ?_
    rw [← ENNReal.ofReal_mul hb]
    exact ENNReal.ofReal_le_ofReal (gap_tile_strip_error_le_mul_div hd1 hr1 hrL hM0 hW hS)
  · have ha : 0 ≤ (L : ℝ) ^ 2 * (r : ℝ) ^ d := by positivity
    rw [lintegral_ofReal_mul_mul μ ha hb]
    refine le_trans (mul_le_mul_right hB' _) ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg hb ha)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [card_tileIndex, Nat.cast_pow]
    exact gap_coarse_term_le hr1 hrL hCr
  · rw [← ENNReal.ofReal_add hx0 hy0, ← ENNReal.ofReal_add (add_nonneg hx0 hy0) hz0,
      ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (gap_mean_sum_le_const_mul_pow_three (Nat.cast_nonneg d) hCg hM
      hCr hLpos (Nat.cast_nonneg r))

end LatticeHC

end
