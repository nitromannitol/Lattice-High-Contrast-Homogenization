import LatticeHC.Model
import LatticeHC.Support.AppendixA.CoarseDefs
import LatticeHC.Support.AppendixA.CoarseDuality
import LatticeHC.Support.AppendixA.CoarseEntryIntegrable
import LatticeHC.Support.AppendixA.CoarseFirstRecursion
import LatticeHC.Support.AppendixA.CoarseGeometricDecay
import LatticeHC.Support.AppendixA.CoarseLaw
import LatticeHC.Support.AppendixA.CoarseMeasurable
import LatticeHC.Support.AppendixA.CoarseMomentBounds
import LatticeHC.Support.AppendixA.CoarseMomentFacts
import LatticeHC.Support.AppendixA.CoarseMomentsLq
import LatticeHC.Support.AppendixA.CoarsePermute
import LatticeHC.Support.AppendixA.CoarseReflect
import LatticeHC.Support.AppendixA.CoarseRestrictMeasurable
import LatticeHC.Support.AppendixA.CoarseSandwichNorm
import LatticeHC.Support.AppendixA.CoarseScaling
import LatticeHC.Support.AppendixA.CoarseSideRate
import LatticeHC.Support.AppendixA.CoarseTranslate
import LatticeHC.Support.AppendixA.CoefficientUpper
import LatticeHC.Support.AppendixA.CoefficientUpperB
import LatticeHC.Support.AppendixA.CorrectorCurl
import LatticeHC.Support.AppendixA.CorrectorDiv
import LatticeHC.Support.AppendixA.CorrectorField
import LatticeHC.Support.AppendixA.CorrectorMean
import LatticeHC.Support.AppendixA.CorrectorPackage
import LatticeHC.Support.AppendixA.CubeTiling
import LatticeHC.Support.AppendixA.DiffusivityIdentification
import LatticeHC.Support.AppendixA.DirichletHarmonic
import LatticeHC.Support.AppendixA.ExpectedCubeForms
import LatticeHC.Support.AppendixA.FaceWeight
import LatticeHC.Support.AppendixA.FiniteRangeTransfer
import LatticeHC.Support.AppendixA.HarmonicCoordinate
import LatticeHC.Support.AppendixA.HypMoments
import LatticeHC.Support.AppendixA.MeanProduct
import LatticeHC.Support.AppendixA.PartitionAverageA
import LatticeHC.Support.AppendixA.PartitionAverageB
import LatticeHC.Support.AppendixA.Sandwich
import LatticeHC.Support.AppendixA.UniverseReduction

/-!
# Comparison of the means at two sides

For `1 ≤ m ≤ L`, `a(L) ≤ a(m) + (d m/L) M` and `b(L) ≤ b(m) + (d m/L) M` (proof of
`p:coarse`): tile `{0, …, L}^d` by cubes of side `m` and unit cubes, use the subadditivity over
partitions, and bound the volume of the unit tiles by Bernoulli's inequality.
-/

universe u

open MeasureTheory ProbabilityTheory Filter Topology LatticeProb Matrix
open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- The cube `z + {0, …, L - 1}^d` of unit cells has `L ^ d` cells. -/
theorem card_cubeCells (z : Site d) (L : ℕ) : (cubeCells z L).card = L ^ d := by
  rw [cubeCells, Fintype.card_piFinset]
  simp [Int.card_Ico]

/-- The volumes of the tiles of a partition of the cells of a cube add up to the volume of the
cube. -/
theorem sum_tile_volumes {ι : Type*} [Fintype ι] (Z : Site d) {L : ℕ} (z : ι → Site d)
    (l : ι → ℕ)
    (hcov : ∀ x : Site d, x ∈ cubeCells Z L ↔ ∃ i, x ∈ cubeCells (z i) (l i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (cubeCells (z i) (l i)) (cubeCells (z j) (l j))) :
    ∑ i, l i ^ d = L ^ d := by
  classical
  have hset : cubeCells Z L = Finset.univ.biUnion fun i => cubeCells (z i) (l i) := by
    ext x
    simp [hcov]
  rw [← card_cubeCells Z L, hset, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun i _ => (card_cubeCells (z i) (l i)).symm
  · intro i _ j _ hij
    exact hdisj i j hij

/-- The arithmetic of a tiling by `n` cubes of side `m` and `k` cells: if `n ≥ ⌊L/m⌋^d` and
`n m^d + k = L^d`, a bound `f L ≤ L^{-d} (n m^d f m + k f 1)` gives `f L ≤ f m + (d m/L) M` when
`f m ≥ 0` and `f 1 ≤ M`. Route: `k/L^d = 1 - n m^d/L^d ≤ 1 - y^d ≤ d (1 - y) ≤ d m/L` with
`y = ⌊L/m⌋ m/L` (Bernoulli, `L - ⌊L/m⌋ m < m`). -/
theorem tile_average_le_of_counts {m L n k : ℕ} (hm : 1 ≤ m) (hL : 1 ≤ L)
    (hn : (L / m) ^ d ≤ n) (hvol : n * m ^ d + k = L ^ d) {M fm f1 fL : ℝ} (hM : 0 ≤ M)
    (hfm : 0 ≤ fm) (hf1 : f1 ≤ M)
    (h : fL ≤ ((L : ℝ) ^ d)⁻¹ * (n * (m : ℝ) ^ d * fm + k * f1)) :
    fL ≤ fm + d * m / L * M := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.2 hL
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hLd : (0 : ℝ) < (L : ℝ) ^ d := pow_pos hLpos d
  have hvolR : (n : ℝ) * (m : ℝ) ^ d + k = (L : ℝ) ^ d := by exact_mod_cast hvol
  have hnR : ((L / m : ℕ) : ℝ) ^ d ≤ n := by exact_mod_cast hn
  have hNm : (L / m : ℕ) * m ≤ L := Nat.div_mul_le_self L m
  have hNmR : ((L / m : ℕ) : ℝ) * m ≤ L := by exact_mod_cast hNm
  have hLlt : L < (L / m + 1) * m := by
    have h1 := Nat.div_add_mod L m
    have h2 := Nat.mod_lt L (show 0 < m by omega)
    nlinarith
  have hLltR : (L : ℝ) < (((L / m : ℕ) : ℝ) + 1) * m := by exact_mod_cast hLlt
  set y : ℝ := ((L / m : ℕ) : ℝ) * m / L with hy
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y ≤ 1 := (div_le_one hLpos).2 hNmR
  have hbern : 1 + d * (y - 1) ≤ y ^ d := by
    have := one_add_mul_le_pow (a := y - 1) (by linarith) d
    rwa [add_sub_cancel] at this
  have hyd : y ^ d * (L : ℝ) ^ d = ((L / m : ℕ) : ℝ) ^ d * (m : ℝ) ^ d := by
    rw [hy, div_pow, mul_pow]
    field_simp
  have hk : (k : ℝ) ≤ (L : ℝ) ^ d * (d * (m / L)) := by
    have h1 : (k : ℝ) = (L : ℝ) ^ d - n * (m : ℝ) ^ d := by linarith
    have h2 : ((L / m : ℕ) : ℝ) ^ d * (m : ℝ) ^ d ≤ n * (m : ℝ) ^ d :=
      mul_le_mul_of_nonneg_right hnR (by positivity)
    have h3 : 1 - y ≤ m / L := by
      rw [hy, one_sub_div hLpos.ne', div_le_div_iff_of_pos_right hLpos]
      linarith
    have h4 : (L : ℝ) ^ d * (1 - y ^ d) ≤ (L : ℝ) ^ d * (d * (m / L)) := by
      refine mul_le_mul_of_nonneg_left ?_ hLd.le
      have : (d : ℝ) * (1 - y) ≤ d * (m / L) :=
        mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg d)
      linarith
    have h5 : (L : ℝ) ^ d * (1 - y ^ d) = (L : ℝ) ^ d - ((L / m : ℕ) : ℝ) ^ d * (m : ℝ) ^ d := by
      rw [mul_sub, mul_one, mul_comm, hyd]
    linarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hmid : fL ≤ fm + ((L : ℝ) ^ d)⁻¹ * k * M := by
    refine h.trans ?_
    have h1 : (n : ℝ) * (m : ℝ) ^ d = (L : ℝ) ^ d - k := by linarith
    rw [h1]
    have h2 : ((L : ℝ) ^ d)⁻¹ * (((L : ℝ) ^ d - k) * fm + k * f1) =
        fm + ((L : ℝ) ^ d)⁻¹ * k * (f1 - fm) := by
      field_simp
      ring
    rw [h2]
    have h3 : f1 - fm ≤ M := by linarith
    have h4 : 0 ≤ ((L : ℝ) ^ d)⁻¹ * k := by positivity
    nlinarith
  have hfin : ((L : ℝ) ^ d)⁻¹ * k ≤ d * (m / L) := by
    rw [inv_mul_le_iff₀ hLd]
    exact hk
  calc fL ≤ fm + ((L : ℝ) ^ d)⁻¹ * k * M := hmid
    _ ≤ fm + d * (m / L) * M := by
        have := mul_le_mul_of_nonneg_right hfin hM
        linarith
    _ = fm + d * m / L * M := by ring

/-- A sum over tiles of two sizes `m` and `1` of a function of the side is the number of tiles of
side `m` times the value at `m`, plus the number of the others times the value at `1`. -/
theorem sum_tile_split {ι : Type*} [Fintype ι] {m : ℕ} (l : ι → ℕ)
    (hl : ∀ i, l i = m ∨ l i = 1) {G : Type*} [AddCommMonoid G] (g : ℕ → G) :
    ∑ i, g (l i) = (Finset.univ.filter fun i => l i = m).card • g m +
      (Finset.univ.filter fun i => l i ≠ m).card • g 1 := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => l i = m)]
  congr 1
  · rw [Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.1 hi).2]), Finset.sum_const]
  · rw [Finset.sum_congr rfl (fun i hi => by
      rw [(hl i).resolve_left (Finset.mem_filter.1 hi).2]), Finset.sum_const]

/-- **The expectation of a pointwise tile-average bound**: if `F w k` are integrable of mean
`α k` for `k ≥ 1`, and `F Z L` is pointwise at most the volume-weighted average of the `F (z i)
(l i)`, then `α L` is at most the same average of the `α (l i)`. -/
theorem integral_le_tile_average {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι] (F : Site d → ℕ → Ω → ℝ) (α : ℕ → ℝ)
    (Z : Site d) {L : ℕ} (hL : 1 ≤ L) (z : ι → Site d) (l : ι → ℕ) (hl : ∀ i, 1 ≤ l i)
    (hint : ∀ w k, 1 ≤ k → Integrable (F w k) μ) (hmean : ∀ w k, 1 ≤ k → ∫ ω, F w k ω ∂μ = α k)
    (hpt : ∀ ω, F Z L ω ≤ ((L : ℝ) ^ d)⁻¹ * ∑ i, (l i : ℝ) ^ d * F (z i) (l i) ω) :
    α L ≤ ((L : ℝ) ^ d)⁻¹ * ∑ i, (l i : ℝ) ^ d * α (l i) := by
  have hsum : Integrable (fun ω => ∑ i, (l i : ℝ) ^ d * F (z i) (l i) ω) μ :=
    integrable_finsetSum _ fun i _ => (hint _ _ (hl i)).const_mul _
  have h1 : ∫ ω, F Z L ω ∂μ ≤ ∫ ω, ((L : ℝ) ^ d)⁻¹ * ∑ i, (l i : ℝ) ^ d * F (z i) (l i) ω ∂μ :=
    integral_mono (hint Z L hL) (hsum.const_mul _) hpt
  rw [integral_const_mul, integral_finsetSum _ fun i _ => (hint _ _ (hl i)).const_mul _] at h1
  simp only [integral_const_mul, hmean _ _ (hl _), hmean Z L hL] at h1
  exact h1

/-- **The means at sides `m ≤ L` are comparable** (proof of `p:coarse`): for every
`1 ≤ m ≤ L`, `a(L) ≤ a(m) + (d m/L) M` and `b(L) ≤ b(m) + (d m/L) M`. Route: `exists_tiling`
with `Z = 0`, `coarseA_le_partition_average` with `p = e_0`, expectations (entries integrable by
`integrable_coarse_entry`; every tile has the means of `CubeMeans`, for every position): with
`N = ⌊L/m⌋` and `x = (N m/L)^d ≤ 1`, `a(L) ≤ x a(m) + (1 - x) a(1) ≤ a(m) + (1 - x) M`, and
`1 - x ≤ d (1 - N m/L) ≤ d m/L` (Bernoulli, `L - m < N m`); same for `b` with
`coarseB_le_partition_average`. -/
theorem mean_le_of_tiles (hd : 1 ≤ d) {M : ℝ} (hM : 1 ≤ M) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {c : Ω → Edge d → ℝ} (hc : ∀ ω e, 0 < c ω e)
    (hcm : ∀ e, Measurable fun ω => c ω e) (hmom : MomentBound μ c M 1) {a b : ℕ → ℝ}
    (hab : CubeMeans μ c hc a b)
    (hbd : ∀ L : ℕ, 1 ≤ L → M⁻¹ ≤ a L ∧ a L ≤ M ∧ M⁻¹ ≤ b L ∧ b L ≤ M ∧ 1 ≤ a L * b L)
    {m L : ℕ} (hm : 1 ≤ m) (hmL : m ≤ L) :
    a L ≤ a m + d * m / L * M ∧ b L ≤ b m + d * m / L * M := by
  classical
  have hL : 1 ≤ L := hm.trans hmL
  obtain ⟨ι, _, z, l, hl, hcov, hdisj, hcount⟩ := exists_tiling (d := d) 0 (L := L) hm
  have hl1 : ∀ i, 1 ≤ l i := fun i => by rcases hl i with h | h <;> omega
  have hvol := sum_tile_volumes 0 z l hcov hdisj
  rw [sum_tile_split l hl (fun t => t ^ d)] at hvol
  simp only [one_pow, smul_eq_mul, mul_one] at hvol
  have hsplit : ∀ f : ℕ → ℝ, ∑ i, (l i : ℝ) ^ d * f (l i) =
      (Finset.univ.filter fun i => l i = m).card * (m : ℝ) ^ d * f m +
        (Finset.univ.filter fun i => l i ≠ m).card * f 1 := by
    intro f
    rw [sum_tile_split l hl (fun t => (t : ℝ) ^ d * f t)]
    simp only [nsmul_eq_mul, Nat.cast_one, one_pow, one_mul, mul_assoc]
  have hM0 : 0 ≤ M := by linarith
  let i₀ : Fin d := ⟨0, hd⟩
  let p : Fin d → ℝ := Pi.single i₀ 1
  have hA := fun ω => coarseA_le_partition_average (c ω) (hc ω) 0 hL z l hl1 hcov hdisj p
  have hB := fun ω => coarseB_le_partition_average (c ω) (hc ω) 0 hL z l hl1 hcov hdisj p
  have hdiag : ∀ A : Matrix (Fin d) (Fin d) ℝ, p ⬝ᵥ (A *ᵥ p) = A i₀ i₀ := fun A => by
    simp only [p, mulVec_single_one, single_dotProduct, one_mul, col_apply]
  have hone : (1 : Matrix (Fin d) (Fin d) ℝ) i₀ i₀ = 1 := Matrix.one_apply_eq i₀
  have hint := fun w k => integrable_coarse_entry (L := k) hc hcm hmom w i₀ i₀
  have haL : a L ≤ ((L : ℝ) ^ d)⁻¹ * ∑ i, (l i : ℝ) ^ d * a (l i) := by
    refine integral_le_tile_average (μ := μ)
      (fun w k ω => coarseA (c ω) w k (fun e _ => hc ω e) i₀ i₀) a 0 hL z l hl1
      (fun w k _ => (hint w k).1) (fun w k hk => ?_) (fun ω => ?_)
    · rw [(hab w k hk i₀ i₀).1, hone, mul_one]
    · have := hA ω
      simp only [hdiag] at this
      exact this
  have hbL : b L ≤ ((L : ℝ) ^ d)⁻¹ * ∑ i, (l i : ℝ) ^ d * b (l i) := by
    refine integral_le_tile_average (μ := μ)
      (fun w k ω => coarseB (c ω) w k (fun e _ => hc ω e) i₀ i₀) b 0 hL z l hl1
      (fun w k _ => (hint w k).2) (fun w k hk => ?_) (fun ω => ?_)
    · rw [(hab w k hk i₀ i₀).2, hone, mul_one]
    · have := hB ω
      simp only [hdiag] at this
      exact this
  have hm1 := hbd m hm
  have h11 := hbd 1 le_rfl
  have hMinv : 0 < M⁻¹ := inv_pos.2 (by linarith)
  rw [hsplit a] at haL
  rw [hsplit b] at hbL
  exact ⟨tile_average_le_of_counts hm hL hcount hvol hM0 (by linarith [hm1.1]) h11.2.1 haL,
    tile_average_le_of_counts hm hL hcount hvol hM0 (by linarith [hm1.2.2.1]) h11.2.2.2.1 hbL⟩

end LatticeHC

end
