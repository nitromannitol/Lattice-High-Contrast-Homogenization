import LatticeHC.Support.TwoScale.EnergySourceIdentity
import LatticeHC.Support.TwoScale.GapMean

/-!
# The bracket of the trial pair, pointwise

Pointwise estimate for `e:local-corrector`: the bracket `Q_L = L^{−(d+2)} (mF)ᵀ g_{U_L} (mF)`
differs from `⟨F, ū⟩_L` by at most the fluctuation pairing, the corrector pairing, the energy
error of the trial function and the gap majorant, and the energy of `u_L − φ` is at most the gap
majorant.
-/

open LatticeProb

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- The double sum of the bracket, `Σ_x Σ_z (m F)_x G(x, z) (m F)_z`, is the quadratic form of the
source `g = m F` against the Dirichlet Green function. -/
theorem sum_sum_mul_dirichletGreen_mul_eq (c : Edge d → ℝ) (L : ℕ) (m F : Site d → ℝ) :
    ∑ x ∈ openBox d L, ∑ z ∈ openBox d L,
        m x * F x * dirichletGreen c (openBox d L) x z * (m z * F z) =
      ∑ x ∈ openBox d L, (m x * F x) *
        ∑ z ∈ openBox d L, dirichletGreen c (openBox d L) x z * (m z * F z) := by
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => by ring

/-- The energy `L² L^{−d} Σ_{x ∈ cube} Σ_j c (x, j) (w(x + e_j) − w(x))²` is nonnegative for
positive conductances. -/
theorem energy_latticeCube_nonneg (c : Edge d → ℝ) (hc : ∀ e, 0 < c e) (L : ℕ)
    (w : Site d → ℝ) :
    0 ≤ (L : ℝ) ^ 2 * (((L : ℝ) ^ d)⁻¹ * ∑ x ∈ latticeCube (0 : Site d) L, ∑ j : Fin d,
      c (x, j) * (w (x + unit j) - w x) ^ 2) := by
  have hs : 0 ≤ ∑ x ∈ latticeCube (0 : Site d) L, ∑ j : Fin d,
      c (x, j) * (w (x + unit j) - w x) ^ 2 :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (hc _).le (sq_nonneg _)
  positivity

/-- **The bracket of the trial pair, pointwise** (`e:local-corrector`): for the trial pair of `ū`
(the homogenized discrete solution with source `F`) with Green flow of `(m − 1)F`, and `u_L` solving
`L² L_c u_L = m F` in the box, the bracket `Q_L = L^{−(d+2)} (mF)ᵀ g_{U_L} (mF)` satisfies
`|Q_L − ⟨F, ū⟩_L| ≤ 2|⟨(m − 1), Fū⟩_L| + 2|⟨mF, φ − ū⟩_L| + |ℰ_L(φ) − L² D cubeAvg|∇ū|²| + 𝓡`,
and `ℰ_L(u_L − φ) ≤ 𝓡`, where `𝓡 = gapMajorant` (`eq_primal_and_energy_le_gap`, `trialPair_spec`,
`greenFlow_spec`, `gap_le_four_mul`, `source_pairing_eq_energy`). -/
theorem abs_bracket_sub_le_and_energy_le (hd : 3 ≤ d) (c : Edge d → ℝ) (hc : ∀ e, 0 < c e)
    (m F : Site d → ℝ) (D : ℝ) (L r : ℕ) (hL : 1 ≤ L) (hr : 1 ≤ r) (ū : Site d → ℝ)
    (uN uD : (Fin d → ℕ) → Site d → ℝ)
    (hpair : ∀ y, IsOptimizerPair c (tileCorner r y) r (fun e _ => hc e) (tileSlope ū r y)
      (D • tileSlope ū r y) (uN y) (uD y))
    (hū0 : ∀ x, x ∉ openBox d L → ū x = 0)
    (hū : ∀ x ∈ openBox d L,
      (L : ℝ) ^ 2 * D * ∑ i, (2 * ū x - ū (x + unit i) - ū (x - unit i)) = F x)
    (uL : Site d → ℝ) (huL0 : ∀ x, x ∉ openBox d L → uL x = 0)
    (huL : ∀ x ∈ openBox d L, (L : ℝ) ^ 2 * condLaplacian c uL x = m x * F x) :
    |(L : ℝ) ^ (-((d : ℝ) + 2)) * ∑ x ∈ openBox d L, ∑ z ∈ openBox d L,
          m x * F x * dirichletGreen c (openBox d L) x z * (m z * F z) -
        ((L : ℝ) ^ d)⁻¹ * ∑ x ∈ openBox d L, F x * ū x| ≤
      2 * |((L : ℝ) ^ d)⁻¹ * ∑ x ∈ openBox d L, (m x - 1) * (F x * ū x)| +
        2 * |((L : ℝ) ^ d)⁻¹ * ∑ x ∈ openBox d L,
          m x * F x * (trialFunction L r ū uD x - ū x)| +
        |(L : ℝ) ^ 2 * cubeAvg 0 L (fun e => c e *
            (trialFunction L r ū uD e.tgt - trialFunction L r ū uD e.src) ^ 2) -
          (L : ℝ) ^ 2 * D * cubeAvg 0 L (fun e => (ū e.tgt - ū e.src) ^ 2)| +
        gapMajorant c hc D L r ū (greenFlow L (fun x => (m x - 1) * F x)) ∧
    (L : ℝ) ^ 2 * (((L : ℝ) ^ d)⁻¹ * ∑ x ∈ latticeCube (0 : Site d) L, ∑ j : Fin d,
        c (x, j) * ((uL (x + unit j) - trialFunction L r ū uD (x + unit j)) -
          (uL x - trialFunction L r ū uD x)) ^ 2) ≤
      gapMajorant c hc D L r ū (greenFlow L (fun x => (m x - 1) * F x)) := by
  classical
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hLd : (0 : ℝ) < (L : ℝ) ^ d := pow_pos hL0 d
  -- the trial pair
  obtain ⟨hI0, hI⟩ := greenFlow_spec hd L (fun x => (m x - 1) * F x)
  obtain ⟨hφ0, hJ0, hJ⟩ := trialPair_spec c hc D L r hr ū uN uD hpair F
    (fun x => (m x - 1) * F x) (greenFlow L fun x => (m x - 1) * F x) hū0 hū hI0 hI
  have hJ' : ∀ x ∈ openBox d L, (L : ℝ) * ∑ j,
      (trialFlow c D L r ū uN (greenFlow L fun x => (m x - 1) * F x) (x - unit j, j) -
        trialFlow c D L r ū uN (greenFlow L fun x => (m x - 1) * F x) (x, j)) =
      m x * F x := fun x hx => by rw [hJ x hx]; ring
  obtain ⟨hQ, hE⟩ := eq_primal_and_energy_le_gap (by omega) c hc L hL (fun x => m x * F x)
    (trialFunction L r ū uD) _ hφ0 hJ0 hJ'
  have hgap := gap_le_four_mul c hc D L r ū uN uD hpair (greenFlow L fun x => (m x - 1) * F x)
  have hEM : _ ≤ gapMajorant c hc D L r ū (greenFlow L fun x => (m x - 1) * F x) :=
    hE.trans hgap
  have hE0 := energy_latticeCube_nonneg c hc L (fun x => ((L : ℝ) ^ 2)⁻¹ *
    ∑ z ∈ openBox d L, dirichletGreen c (openBox d L) x z * (m z * F z) -
      trialFunction L r ū uD x)
  beta_reduce at hE0
  have hq := source_pairing_eq_energy L D ū F hū0 hū
  -- the bracket is the quadratic form
  rw [Real.rpow_neg hL0.le, show (d : ℝ) + 2 = ((d + 2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    sum_sum_mul_dirichletGreen_mul_eq c L m F]
  -- the splitting of the pairings
  have hsplit : ((L : ℝ) ^ d)⁻¹ * ∑ x ∈ openBox d L, (m x * F x) * trialFunction L r ū uD x -
      ((L : ℝ) ^ d)⁻¹ * ∑ x ∈ openBox d L, F x * ū x =
      ((L : ℝ) ^ d)⁻¹ * ∑ x ∈ openBox d L, (m x - 1) * (F x * ū x) +
        ((L : ℝ) ^ d)⁻¹ * ∑ x ∈ openBox d L,
          m x * F x * (trialFunction L r ū uD x - ū x) := by
    rw [← mul_sub, ← mul_add, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun x _ => by ring
  -- the second conjunct
  have hu : ∀ x, uL x = ((L : ℝ) ^ 2)⁻¹ *
      ∑ z ∈ openBox d L, dirichletGreen c (openBox d L) x z * (m z * F z) :=
    eq_inv_mul_dirichletGreen_of_mul_condLaplacian (by omega) c hc (openBox d L) uL
      (fun x => m x * F x) (pow_pos hL0 2).ne' huL0 huL
  refine ⟨?_, ?_⟩
  · set A := ((L : ℝ) ^ d)⁻¹ * ∑ x ∈ openBox d L, (m x - 1) * (F x * ū x) with hA
    set B := ((L : ℝ) ^ d)⁻¹ * ∑ x ∈ openBox d L,
      m x * F x * (trialFunction L r ū uD x - ū x) with hB
    have hA1 := le_abs_self A
    have hA2 := neg_abs_le A
    have hB1 := le_abs_self B
    have hB2 := neg_abs_le B
    have hT1 := le_abs_self ((L : ℝ) ^ 2 * cubeAvg 0 L (fun e => c e *
            (trialFunction L r ū uD e.tgt - trialFunction L r ū uD e.src) ^ 2) -
          (L : ℝ) ^ 2 * D * cubeAvg 0 L (fun e => (ū e.tgt - ū e.src) ^ 2))
    have hT2 := neg_abs_le ((L : ℝ) ^ 2 * cubeAvg 0 L (fun e => c e *
            (trialFunction L r ū uD e.tgt - trialFunction L r ū uD e.src) ^ 2) -
          (L : ℝ) ^ 2 * D * cubeAvg 0 L (fun e => (ū e.tgt - ū e.src) ^ 2))
    rw [abs_le]
    constructor <;> linarith
  · simp only [hu]
    exact hEM

end LatticeHC

end
