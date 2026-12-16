import LatticeHC.Model
import LatticeHC.Support.AppendixA.AntitoneMeans
import LatticeHC.Support.AppendixA.CoarseComparison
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
import LatticeHC.Support.AppendixA.DeviationBound
import LatticeHC.Support.AppendixA.DiffusivityIdentification
import LatticeHC.Support.AppendixA.DirichletHarmonic
import LatticeHC.Support.AppendixA.EffectivePositive
import LatticeHC.Support.AppendixA.EffectiveUpper
import LatticeHC.Support.AppendixA.ExpectedCubeForms
import LatticeHC.Support.AppendixA.FaceWeight
import LatticeHC.Support.AppendixA.FiniteRangeTransfer
import LatticeHC.Support.AppendixA.FluctuationGap
import LatticeHC.Support.AppendixA.HarmonicCoordinate
import LatticeHC.Support.AppendixA.HypMoments
import LatticeHC.Support.AppendixA.MeanProduct
import LatticeHC.Support.AppendixA.MeanTiles
import LatticeHC.Support.AppendixA.PartitionAverageA
import LatticeHC.Support.AppendixA.PartitionAverageB
import LatticeHC.Support.AppendixA.Sandwich
import LatticeHC.Support.AppendixA.ScalarMeans
import LatticeHC.Support.AppendixA.UniverseReduction

/-!
# Concentration of block averages under a finite range of dependence

The `L²` form of (e:FR-conc): if `3^ℓ > R`, the average of the coarse-grained matrices over
the children at scale `ℓ` of `□_k` has variance at most `2d 3^d 3^{−d(k−ℓ)} v_ℓ`. Children whose
indices differ by at least two in some coordinate are at distance greater than `R`, hence
independent, and every child has at most `3^d` near neighbours.
-/

universe u

open MeasureTheory ProbabilityTheory Filter Topology LatticeProb Matrix
open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- **Variance of a sum with a bounded dependency degree.** If the centred square-integrable
variables `X y`, `y ∈ s`, have second moments at most `σ`, `X y` and `X y'` are independent unless
`near y y'`, and each `y` has at most `K` near partners in `s`, then
`E (∑ X y)² ≤ |s| K σ`: the cross terms of independent pairs vanish, and the others are at most
`(E X y² + E X y'²)/2`. -/
theorem integral_sq_sum_le_of_indep_of_near {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (s : Finset ι) (X : ι → Ω → ℝ) (near : ι → ι → Prop)
    [DecidableRel near] (K : ℕ) {σ : ℝ} (hσ : 0 ≤ σ)
    (hmem : ∀ y ∈ s, MemLp (X y) 2 μ) (hmean : ∀ y ∈ s, ∫ ω, X y ω ∂μ = 0)
    (hvar : ∀ y ∈ s, ∫ ω, X y ω ^ 2 ∂μ ≤ σ)
    (hind : ∀ y ∈ s, ∀ y' ∈ s, ¬ near y y' → IndepFun (X y) (X y') μ)
    (hdeg : ∀ y ∈ s, (s.filter (near y)).card ≤ K) :
    ∫ ω, (∑ y ∈ s, X y ω) ^ 2 ∂μ ≤ s.card * K * σ := by
  have hint : ∀ y ∈ s, ∀ y' ∈ s, Integrable (fun ω => X y ω * X y' ω) μ :=
    fun y hy y' hy' => (hmem y hy).integrable_mul (hmem y' hy')
  have hsq : ∀ y ∈ s, Integrable (fun ω => X y ω ^ 2) μ := fun y hy =>
    (memLp_two_iff_integrable_sq (hmem y hy).aestronglyMeasurable).1 (hmem y hy)
  have hcross : ∀ y ∈ s, ∀ y' ∈ s,
      ∫ ω, X y ω * X y' ω ∂μ ≤ if near y y' then σ else 0 := by
    intro y hy y' hy'
    split_ifs with h
    · calc ∫ ω, X y ω * X y' ω ∂μ ≤ ∫ ω, (X y ω ^ 2 + X y' ω ^ 2) / 2 ∂μ :=
            integral_mono (hint y hy y' hy') (((hsq y hy).add (hsq y' hy')).div_const 2)
              fun ω => by nlinarith [sq_nonneg (X y ω - X y' ω)]
        _ = (∫ ω, X y ω ^ 2 ∂μ + ∫ ω, X y' ω ^ 2 ∂μ) / 2 := by
            rw [integral_div, integral_add (hsq y hy) (hsq y' hy')]
        _ ≤ σ := by linarith [hvar y hy, hvar y' hy']
    · have h0 := (hind y hy y' hy' h).integral_mul_eq_mul_integral
        (hmem y hy).aestronglyMeasurable (hmem y' hy').aestronglyMeasurable
      simp only [Pi.mul_apply] at h0
      rw [h0, hmean y hy, zero_mul]
  calc ∫ ω, (∑ y ∈ s, X y ω) ^ 2 ∂μ
      = ∑ y ∈ s, ∑ y' ∈ s, ∫ ω, X y ω * X y' ω ∂μ := by
        have h : ∀ ω, (∑ y ∈ s, X y ω) ^ 2 = ∑ y ∈ s, ∑ y' ∈ s, X y ω * X y' ω :=
          fun ω => by rw [sq, Finset.sum_mul_sum]
        simp_rw [h]
        rw [integral_finsetSum _ fun y hy =>
          integrable_finsetSum _ fun y' hy' => hint y hy y' hy']
        refine Finset.sum_congr rfl fun y hy => ?_
        rw [integral_finsetSum _ fun y' hy' => hint y hy y' hy']
    _ ≤ ∑ y ∈ s, ((K : ℝ) * σ) := by
        refine Finset.sum_le_sum fun y hy => ?_
        calc ∑ y' ∈ s, ∫ ω, X y ω * X y' ω ∂μ
            ≤ ∑ y' ∈ s, if near y y' then σ else 0 :=
              Finset.sum_le_sum fun y' hy' => hcross y hy y' hy'
          _ = (s.filter (near y)).card * σ := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          _ ≤ K * σ := mul_le_mul_of_nonneg_right (by exact_mod_cast hdeg y hy) hσ
    _ = s.card * K * σ := by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- The squared Euclidean norm of a column of a matrix is at most its squared operator norm. -/
theorem sum_sq_column_le_opNorm_sq (M : Matrix (Fin d) (Fin d) ℝ) (j : Fin d) :
    ∑ i, M i j ^ 2 ≤ ‖M‖ ^ 2 := by
  have h := Matrix.l2_opNorm_mulVec M (EuclideanSpace.single j (1 : ℝ))
  have h1 : ‖(EuclideanSpace.equiv (Fin d) ℝ).symm
      (M *ᵥ (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin d)).ofLp)‖ ^ 2 =
        ∑ i, M i j ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  rw [← h1]
  have h2 : ‖(EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin d))‖ = 1 := by simp
  rw [h2, mul_one] at h
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

/-- The sum of the squares of the entries of a square matrix is at most `d` times the squared
operator norm: this is the bound `‖M‖_F² ≤ d ‖M‖²` of the Frobenius norm. -/
theorem sum_sq_entries_le_card_mul_opNorm_sq (M : Matrix (Fin d) (Fin d) ℝ) :
    ∑ i, ∑ j, M i j ^ 2 ≤ d * ‖M‖ ^ 2 := by
  rw [Finset.sum_comm]
  calc ∑ j, ∑ i, M i j ^ 2 ≤ ∑ _j : Fin d, ‖M‖ ^ 2 :=
        Finset.sum_le_sum fun j _ => sum_sq_column_le_opNorm_sq M j
    _ = d * ‖M‖ ^ 2 := by simp

/-- The squared operator norm of a square matrix is at most the sum of the squares of its
entries (the operator norm is at most the Frobenius norm). -/
theorem opNorm_sq_le_sum_sq_entries (M : Matrix (Fin d) (Fin d) ℝ) :
    ‖M‖ ^ 2 ≤ ∑ i, ∑ j, M i j ^ 2 := by
  have hS : 0 ≤ ∑ i, ∑ j, M i j ^ 2 := by positivity
  have hle : ‖M‖ ≤ Real.sqrt (∑ i, ∑ j, M i j ^ 2) := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
    have hT : ((toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) M) x =
        WithLp.toLp 2 (M *ᵥ x.ofLp) := rfl
    rw [hT]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt hS, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => M i j) (fun j => x.ofLp j)
    simpa [Matrix.mulVec, dotProduct, Finset.sum_mul, mul_comm] using h
  calc ‖M‖ ^ 2 ≤ Real.sqrt (∑ i, ∑ j, M i j ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = ∑ i, ∑ j, M i j ^ 2 := Real.sq_sqrt hS

/-- The pair `(A_{z+□}, B_{z+□})` of coarse-grained matrices of the cube `z + {0,…,L}^d`, as a
point of the product of two spaces of functions of the entries. -/
def coarsePair (c : Edge d → ℝ) (hc : ∀ e, 0 < c e) (z : Site d) (L : ℕ) :
    (Fin d → Fin d → ℝ) × (Fin d → Fin d → ℝ) :=
  (coarseA c z L fun e _ => hc e, coarseB c z L fun e _ => hc e)

/-- Two sites in cubes `z + {0,…,L}^d` and `z' + {0,…,L}^d` with `z_i + 2L ≤ z'_i` in some
coordinate `i` are at `ℓ^∞` distance at least `L`. -/
theorem le_supDist_of_mem_latticeCube {L : ℕ} {z z' x x' : Site d} (hx : x ∈ latticeCube z L)
    (hx' : x' ∈ latticeCube z' L) (i : Fin d) (hgap : z i + 2 * L ≤ z' i) :
    (L : ℝ) ≤ supDist x x' ∧ (L : ℝ) ≤ supDist x' x := by
  rw [mem_latticeCube_iff_coord] at hx hx'
  have h1 := hx i
  have h2 := hx' i
  have hsup : ∀ u v : Site d, ((u - v) i).natAbs ≤ supNorm (u - v) := fun u v =>
    Finset.le_sup (f := fun i => ((u - v) i).natAbs) (Finset.mem_univ i)
  constructor
  · have h3 := hsup x x'
    have h4 : L ≤ ((x - x') i).natAbs := by simp only [Pi.sub_apply]; omega
    unfold supDist
    exact_mod_cast h4.trans h3
  · have h3 := hsup x' x
    have h4 : L ≤ ((x' - x) i).natAbs := by simp only [Pi.sub_apply]; omega
    unfold supDist
    exact_mod_cast h4.trans h3

/-- The edges of two cubes `z + {0,…,L}^d`, `z' + {0,…,L}^d` with `z_i + 2L ≤ z'_i` are far apart
at every range `R < L`. -/
theorem pairwiseFar_edgesOf_pair {R : ℝ} {L : ℕ} (hL : R < L) {z z' : Site d} (i : Fin d)
    (hgap : z i + 2 * L ≤ z' i) :
    PairwiseFar R fun k : Fin 2 => (↑(edgesOf (![z, z'] k) L) : Set (Edge d)) := by
  have hmem : ∀ {w : Site d} {e : Edge d} {x : Site d}, e ∈ edgesOf w L →
      x ∈ ({e.src, e.tgt} : Set (Site d)) → x ∈ latticeCube w L := by
    intro w e x he hx
    simp only [edgesOf, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at he
    rcases hx with rfl | rfl
    · exact he.1
    · exact he.2
  intro k l hkl e he e' he' x hx x' hx'
  fin_cases k <;> fin_cases l
  · exact absurd rfl hkl
  · exact lt_of_lt_of_le hL (le_supDist_of_mem_latticeCube (hmem he hx) (hmem he' hx') i hgap).1
  · exact lt_of_lt_of_le hL (le_supDist_of_mem_latticeCube (hmem he' hx') (hmem he hx) i hgap).2
  · exact absurd rfl hkl

/-- The pair of coarse-grained matrices of two cubes `z + {0,…,L}^d`, `z' + {0,…,L}^d` with
`z_i + 2L ≤ z'_i` in some coordinate, `L > R`, are independent under a finite range `R`, as
functions of the pairs `(A, B)`. -/
theorem indepFun_coarse_pair_of_far {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {c : Ω → Edge d → ℝ} (hc : ∀ ω e, 0 < c ω e) {R : ℝ}
    (hfr : FiniteRange R μ c) {L : ℕ} (hL : R < L) {z z' : Site d} (i : Fin d)
    (hgap : z i + 2 * L ≤ z' i)
    {φ ψ : (Fin d → Fin d → ℝ) × (Fin d → Fin d → ℝ) → ℝ} (hφ : Measurable φ)
    (hψ : Measurable ψ) :
    IndepFun (fun ω => φ (coarsePair (c ω) (hc ω) z L))
      (fun ω => ψ (coarsePair (c ω) (hc ω) z' L)) μ := by
  have h := iIndepFun_coarse_of_far hc hfr ![z, z'] L (pairwiseFar_edgesOf_pair hL i hgap)
  have h01 := h.indepFun (i := 0) (j := 1) (by decide)
  have hg : Measurable fun M : Fin d → Fin d → ℝ × ℝ =>
      ((fun i j => (M i j).1, fun i j => (M i j).2) :
        (Fin d → Fin d → ℝ) × (Fin d → Fin d → ℝ)) :=
    Measurable.prodMk
      (measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j =>
        measurable_fst.comp ((measurable_pi_apply j).comp (measurable_pi_apply i)))
      (measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j =>
        measurable_snd.comp ((measurable_pi_apply j).comp (measurable_pi_apply i)))
  exact h01.comp (hφ.comp hg) (hψ.comp hg)

/-- The pair `(A_{z+□}, B_{z+□})` of coarse-grained matrices is a measurable function of the
conductances. -/
theorem measurable_coarsePair {Ω : Type*} [MeasurableSpace Ω] {c : Ω → Edge d → ℝ}
    (hcm : ∀ e, Measurable fun ω => c ω e) (hc : ∀ ω e, 0 < c ω e) (z : Site d) (L : ℕ) :
    Measurable fun ω => coarsePair (c ω) (hc ω) z L :=
  Measurable.prodMk
    (measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j =>
      measurable_coarseA_cube hcm hc z L i j)
    (measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j =>
      measurable_coarseB_cube hcm hc z L i j)

/-- **Stationarity of the law of the pair of coarse-grained matrices.** The law of
`(A_{z+□}, B_{z+□})` does not depend on `z`. -/
theorem map_coarsePair_shift {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Ω → Edge d → ℝ} (hc : ∀ ω e, 0 < c ω e) (hcm : ∀ e, Measurable fun ω => c ω e)
    (hst : IsEdgeShiftStationary (μ.map c)) (z : Site d) (L : ℕ) :
    μ.map (fun ω => coarsePair (c ω) (hc ω) z L) =
      μ.map (fun ω => coarsePair (c ω) (hc ω) 0 L) := by
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  rw [lintegral_map hF (measurable_coarsePair hcm hc z L),
    lintegral_map hF (measurable_coarsePair hcm hc 0 L)]
  exact lintegral_coarse_shift hc hcm hst z L hF

/-- **Transfer of moments between cubes.** The mean and the membership in `L²` of a measurable
function of the pair `(A_{z+□}, B_{z+□})` do not depend on `z`. -/
theorem integral_memLp_coarsePair_shift {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Ω → Edge d → ℝ} (hc : ∀ ω e, 0 < c ω e) (hcm : ∀ e, Measurable fun ω => c ω e)
    (hst : IsEdgeShiftStationary (μ.map c)) (z : Site d) (L : ℕ)
    {ψ : (Fin d → Fin d → ℝ) × (Fin d → Fin d → ℝ) → ℝ} (hψ : Measurable ψ) :
    (∫ ω, ψ (coarsePair (c ω) (hc ω) z L) ∂μ = ∫ ω, ψ (coarsePair (c ω) (hc ω) 0 L) ∂μ) ∧
      (MemLp (fun ω => ψ (coarsePair (c ω) (hc ω) 0 L)) 2 μ →
        MemLp (fun ω => ψ (coarsePair (c ω) (hc ω) z L)) 2 μ) := by
  have hmap := map_coarsePair_shift hc hcm hst z L
  have h1 := (measurable_coarsePair hcm hc z L).aemeasurable (μ := μ)
  have h0 := (measurable_coarsePair hcm hc 0 L).aemeasurable (μ := μ)
  refine ⟨?_, fun h => ?_⟩
  · rw [← integral_map h1 hψ.aestronglyMeasurable, ← integral_map h0 hψ.aestronglyMeasurable,
      hmap]
  · have h' := (memLp_map_measure_iff (p := 2) (hψ.aestronglyMeasurable) h0).2 h
    rw [← hmap] at h'
    exact (memLp_map_measure_iff (hψ.aestronglyMeasurable) h1).1 h'

/-- The index set `{0,…,3^{k-ℓ}-1}^d` of the children of `□_k` has `3^{d(k-ℓ)}` elements. -/
theorem card_child_index (k ℓ : ℕ) :
    (Fintype.piFinset fun _ : Fin d => Finset.range (3 ^ (k - ℓ))).card = 3 ^ (d * (k - ℓ)) := by
  rw [Fintype.card_piFinset]
  simp [← pow_mul, mul_comm]

/-- **Variance of the average over the children of a cube.** For a measurable functional `φ` of
the pair of matrices `(A_{□_ℓ}, B_{□_ℓ})` that is centred and square integrable, the average of
`φ` over the children `3^ℓ y + □_ℓ`, `y ∈ {0,…,3^{k-ℓ}-1}^d`, of `□_k` has second moment at most
`3^d N⁻¹ E φ²`, `N = 3^{d(k-ℓ)}`, if `3^ℓ > R`. The children `y`, `y'` with `‖y - y'‖_∞ ≥ 2`
are independent; each child has at most `3^d` others with `‖y - y'‖_∞ ≤ 1`; all the laws are
the same. -/
theorem child_average_variance {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {c : Ω → Edge d → ℝ} (hc : ∀ ω e, 0 < c ω e)
    (hcm : ∀ e, Measurable fun ω => c ω e) {R : ℝ} (hst : IsEdgeShiftStationary (μ.map c))
    (hfr : FiniteRange R μ c) {ℓ k : ℕ} (hR : R < (3 : ℝ) ^ ℓ)
    {φ : (Fin d → Fin d → ℝ) × (Fin d → Fin d → ℝ) → ℝ} (hφ : Measurable φ)
    (hmem : MemLp (fun ω => φ (coarsePair (c ω) (hc ω) 0 (3 ^ ℓ))) 2 μ)
    (hmean : ∫ ω, φ (coarsePair (c ω) (hc ω) 0 (3 ^ ℓ)) ∂μ = 0) :
    ∫⁻ ω, ENNReal.ofReal (((((3 : ℝ) ^ (d * (k - ℓ)))⁻¹ *
        ∑ y ∈ Fintype.piFinset fun _ : Fin d => Finset.range (3 ^ (k - ℓ)),
          φ (coarsePair (c ω) (hc ω) (fun i => (3 ^ ℓ * y i : ℤ)) (3 ^ ℓ))) ^ 2)) ∂μ ≤
      ENNReal.ofReal (3 ^ d * ((3 : ℝ) ^ (d * (k - ℓ)))⁻¹) *
        ∫⁻ ω, ENNReal.ofReal (φ (coarsePair (c ω) (hc ω) 0 (3 ^ ℓ)) ^ 2) ∂μ := by
  classical
  set Y : Finset (Fin d → ℕ) := Fintype.piFinset fun _ : Fin d => Finset.range (3 ^ (k - ℓ))
    with hY
  set zc : (Fin d → ℕ) → Site d := fun y i => (3 ^ ℓ * y i : ℤ) with hzc
  set X : (Fin d → ℕ) → Ω → ℝ := fun y ω => φ (coarsePair (c ω) (hc ω) (zc y) (3 ^ ℓ)) with hX
  set N : ℝ := (3 : ℝ) ^ (d * (k - ℓ)) with hN
  have hNpos : 0 < N := by positivity
  have hcard : (Y.card : ℝ) = N := by
    rw [hY, card_child_index]
    simp [hN]
  set σ : ℝ := ∫ ω, φ (coarsePair (c ω) (hc ω) 0 (3 ^ ℓ)) ^ 2 ∂μ with hσ
  have hσ0 : 0 ≤ σ := integral_nonneg fun ω => sq_nonneg _
  have hsq0 : Integrable (fun ω => φ (coarsePair (c ω) (hc ω) 0 (3 ^ ℓ)) ^ 2) μ :=
    hmem.integrable_sq
  have hXmem : ∀ y, MemLp (X y) 2 μ := fun y =>
    (integral_memLp_coarsePair_shift hc hcm hst (zc y) (3 ^ ℓ) hφ).2 hmem
  have hXmean : ∀ y, ∫ ω, X y ω ∂μ = 0 := fun y => by
    rw [hX]
    simp only
    rw [(integral_memLp_coarsePair_shift hc hcm hst (zc y) (3 ^ ℓ) hφ).1, hmean]
  have hXvar : ∀ y, ∫ ω, X y ω ^ 2 ∂μ = σ := fun y => by
    have hφ2 : Measurable fun p => φ p ^ 2 := hφ.pow_const 2
    exact (integral_memLp_coarsePair_shift hc hcm hst (zc y) (3 ^ ℓ) hφ2).1
  have hL : R < ((3 ^ ℓ : ℕ) : ℝ) := by simpa using hR
  have hind : ∀ y ∈ Y, ∀ y' ∈ Y, y' ∉ Fintype.piFinset (fun i => Finset.Icc (y i - 1) (y i + 1)) →
      IndepFun (X y) (X y') μ := by
    intro y _ y' _ hn
    rw [Fintype.mem_piFinset, not_forall] at hn
    obtain ⟨i, hi⟩ := hn
    rw [Finset.mem_Icc] at hi
    have h3 : (0 : ℤ) ≤ 3 ^ ℓ := by positivity
    by_cases h : y i + 2 ≤ y' i
    · refine indepFun_coarse_pair_of_far hc hfr hL i ?_ hφ hφ
      have h' : (y i : ℤ) + 2 ≤ y' i := by exact_mod_cast h
      simp only [hzc]
      push_cast
      nlinarith
    · have h' : y' i + 2 ≤ y i := by omega
      refine (indepFun_coarse_pair_of_far hc hfr hL i ?_ hφ hφ).symm
      have h'' : (y' i : ℤ) + 2 ≤ y i := by exact_mod_cast h'
      simp only [hzc]
      push_cast
      nlinarith
  have hdeg : ∀ y ∈ Y, (Y.filter fun y' => y' ∈ Fintype.piFinset
      (fun i => Finset.Icc (y i - 1) (y i + 1))).card ≤ 3 ^ d := by
    intro y _
    calc _ ≤ (Fintype.piFinset (fun i => Finset.Icc (y i - 1) (y i + 1))).card :=
          Finset.card_le_card fun y' hy' => (Finset.mem_filter.1 hy').2
      _ = ∏ i, (Finset.Icc (y i - 1) (y i + 1)).card := Fintype.card_piFinset _
      _ ≤ 3 ^ d := by
          refine (Finset.prod_le_pow_card _ _ 3 fun i _ => ?_).trans (by simp)
          rw [Nat.card_Icc]
          omega
  have hmain := integral_sq_sum_le_of_indep_of_near (μ := μ) Y X
    (fun y y' => y' ∈ Fintype.piFinset (fun i => Finset.Icc (y i - 1) (y i + 1))) (3 ^ d) hσ0
    (fun y _ => hXmem y) (fun y _ => hXmean y) (fun y _ => (hXvar y).le) hind hdeg
  have hE : MemLp (fun ω => N⁻¹ * ∑ y ∈ Y, X y ω) 2 μ :=
    (memLp_finsetSum Y fun y _ => hXmem y).const_mul _
  have hreal : ∫ ω, (N⁻¹ * ∑ y ∈ Y, X y ω) ^ 2 ∂μ ≤ 3 ^ d * N⁻¹ * σ := by
    calc ∫ ω, (N⁻¹ * ∑ y ∈ Y, X y ω) ^ 2 ∂μ = N⁻¹ ^ 2 * ∫ ω, (∑ y ∈ Y, X y ω) ^ 2 ∂μ := by
          simp_rw [mul_pow]
          rw [integral_const_mul]
      _ ≤ N⁻¹ ^ 2 * (Y.card * ((3 ^ d : ℕ) : ℝ) * σ) :=
          mul_le_mul_of_nonneg_left hmain (by positivity)
      _ = 3 ^ d * N⁻¹ * σ := by
          rw [hcard]
          push_cast
          field_simp
  calc ∫⁻ ω, ENNReal.ofReal ((N⁻¹ * ∑ y ∈ Y, X y ω) ^ 2) ∂μ
      = ENNReal.ofReal (∫ ω, (N⁻¹ * ∑ y ∈ Y, X y ω) ^ 2 ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal hE.integrable_sq
          (Filter.Eventually.of_forall fun _ => sq_nonneg _)).symm
    _ ≤ ENNReal.ofReal (3 ^ d * N⁻¹ * σ) := ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal (3 ^ d * N⁻¹) * ENNReal.ofReal σ := ENNReal.ofReal_mul (by positivity)
    _ = _ := by
        rw [hσ, ofReal_integral_eq_lintegral_ofReal hsq0
          (Filter.Eventually.of_forall fun _ => sq_nonneg _)]

/-- Entries of the centred average over the children: the average of the centred entries. -/
theorem avg_sub_smul_one_apply (k ℓ : ℕ) (M : (Fin d → ℕ) → Matrix (Fin d) (Fin d) ℝ) (a : ℝ)
    (i j : Fin d) :
    (((3 : ℝ) ^ (d * (k - ℓ)))⁻¹ •
        ∑ y ∈ Fintype.piFinset fun _ : Fin d => Finset.range (3 ^ (k - ℓ)), M y -
      a • (1 : Matrix (Fin d) (Fin d) ℝ)) i j =
    ((3 : ℝ) ^ (d * (k - ℓ)))⁻¹ *
      ∑ y ∈ Fintype.piFinset fun _ : Fin d => Finset.range (3 ^ (k - ℓ)),
        (M y i j - a * (1 : Matrix (Fin d) (Fin d) ℝ) i j) := by
  have hcard := card_child_index (d := d) k ℓ
  have hN : ((3 : ℝ) ^ (d * (k - ℓ))) ≠ 0 := by positivity
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
  push_cast
  field_simp

/-- The entries of `S_A - a Id`, with `S_A` the average of `A_□` over the children of `□_k`. -/
theorem childAvgA_sub_smul_one_apply (c : Edge d → ℝ) (hc : ∀ e, 0 < c e) (ℓ k : ℕ) (a : ℝ)
    (i j : Fin d) :
    (childAvgA c hc ℓ k - a • (1 : Matrix (Fin d) (Fin d) ℝ)) i j =
      ((3 : ℝ) ^ (d * (k - ℓ)))⁻¹ *
        ∑ y ∈ Fintype.piFinset fun _ : Fin d => Finset.range (3 ^ (k - ℓ)),
          (coarseA c (fun i => (3 ^ ℓ * y i : ℤ)) (3 ^ ℓ) (fun e _ => hc e) i j -
            a * (1 : Matrix (Fin d) (Fin d) ℝ) i j) :=
  avg_sub_smul_one_apply k ℓ
    (fun y => coarseA c (fun i => (3 ^ ℓ * y i : ℤ)) (3 ^ ℓ) (fun e _ => hc e)) a i j

/-- The entries of `S_B - b Id`, with `S_B` the average of `B_□` over the children of `□_k`. -/
theorem childAvgB_sub_smul_one_apply (c : Edge d → ℝ) (hc : ∀ e, 0 < c e) (ℓ k : ℕ) (b : ℝ)
    (i j : Fin d) :
    (childAvgB c hc ℓ k - b • (1 : Matrix (Fin d) (Fin d) ℝ)) i j =
      ((3 : ℝ) ^ (d * (k - ℓ)))⁻¹ *
        ∑ y ∈ Fintype.piFinset fun _ : Fin d => Finset.range (3 ^ (k - ℓ)),
          (coarseB c (fun i => (3 ^ ℓ * y i : ℤ)) (3 ^ ℓ) (fun e _ => hc e) i j -
            b * (1 : Matrix (Fin d) (Fin d) ℝ) i j) :=
  avg_sub_smul_one_apply k ℓ
    (fun y => coarseB c (fun i => (3 ^ ℓ * y i : ℤ)) (3 ^ ℓ) (fun e _ => hc e)) b i j

/-- A matrix pair has `ofReal (max ‖M‖ ‖N‖)² ≤ ∑ᵢⱼ (ofReal Mᵢⱼ² + ofReal Nᵢⱼ²)` (the operator norm
is at most the Frobenius norm, and `max(x, y)² ≤ x² + y²`). -/
theorem ofReal_max_opNorm_sq_le_sum (M N : Matrix (Fin d) (Fin d) ℝ) :
    ENNReal.ofReal (max ‖M‖ ‖N‖) ^ 2 ≤
      ∑ i, ∑ j, (ENNReal.ofReal (M i j ^ 2) + ENNReal.ofReal (N i j ^ 2)) := by
  have hM := opNorm_sq_le_sum_sq_entries M
  have hN := opNorm_sq_le_sum_sq_entries N
  have h1 : max ‖M‖ ‖N‖ ^ 2 ≤ ∑ i, ∑ j, (M i j ^ 2 + N i j ^ 2) := by
    simp only [Finset.sum_add_distrib]
    have hM0 : 0 ≤ ∑ i, ∑ j, M i j ^ 2 := by positivity
    have hN0 : 0 ≤ ∑ i, ∑ j, N i j ^ 2 := by positivity
    rcases max_choice ‖M‖ ‖N‖ with h | h <;> rw [h] <;> linarith
  have h2 : ∀ i j, 0 ≤ M i j ^ 2 + N i j ^ 2 := fun i j => by positivity
  calc ENNReal.ofReal (max ‖M‖ ‖N‖) ^ 2 = ENNReal.ofReal (max ‖M‖ ‖N‖ ^ 2) :=
        (ENNReal.ofReal_pow (le_max_of_le_left (norm_nonneg _)) 2).symm
    _ ≤ ENNReal.ofReal (∑ i, ∑ j, (M i j ^ 2 + N i j ^ 2)) := ENNReal.ofReal_le_ofReal h1
    _ = ∑ i, ∑ j, (ENNReal.ofReal (M i j ^ 2) + ENNReal.ofReal (N i j ^ 2)) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun i _ =>
          Finset.sum_nonneg fun j _ => h2 i j]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [ENNReal.ofReal_sum_of_nonneg fun j _ => h2 i j]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]

/-- The converse bound: `∑ᵢⱼ (ofReal Mᵢⱼ² + ofReal Nᵢⱼ²) ≤ 2d · ofReal (max ‖M‖ ‖N‖)²`. -/
theorem sum_ofReal_sq_entries_le (M N : Matrix (Fin d) (Fin d) ℝ) :
    ∑ i, ∑ j, (ENNReal.ofReal (M i j ^ 2) + ENNReal.ofReal (N i j ^ 2)) ≤
      ENNReal.ofReal (2 * d) * ENNReal.ofReal (max ‖M‖ ‖N‖) ^ 2 := by
  have hM := sum_sq_entries_le_card_mul_opNorm_sq M
  have hN := sum_sq_entries_le_card_mul_opNorm_sq N
  have hMm : ‖M‖ ^ 2 ≤ max ‖M‖ ‖N‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) 2
  have hNm : ‖N‖ ^ 2 ≤ max ‖M‖ ‖N‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) 2
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h1 : ∑ i, ∑ j, (M i j ^ 2 + N i j ^ 2) ≤ 2 * d * max ‖M‖ ‖N‖ ^ 2 := by
    simp only [Finset.sum_add_distrib]
    nlinarith [mul_le_mul_of_nonneg_left hMm hd, mul_le_mul_of_nonneg_left hNm hd]
  have h2 : ∀ i j, 0 ≤ M i j ^ 2 + N i j ^ 2 := fun i j => by positivity
  calc ∑ i, ∑ j, (ENNReal.ofReal (M i j ^ 2) + ENNReal.ofReal (N i j ^ 2))
      = ENNReal.ofReal (∑ i, ∑ j, (M i j ^ 2 + N i j ^ 2)) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun i _ =>
          Finset.sum_nonneg fun j _ => h2 i j]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [ENNReal.ofReal_sum_of_nonneg fun j _ => h2 i j]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    _ ≤ ENNReal.ofReal (2 * d * max ‖M‖ ‖N‖ ^ 2) := ENNReal.ofReal_le_ofReal h1
    _ = ENNReal.ofReal (2 * d) * ENNReal.ofReal (max ‖M‖ ‖N‖) ^ 2 := by
        rw [ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_pow (le_max_of_le_left (norm_nonneg _))]

/-- An entry of a matrix has squared absolute value at most the squared operator norm. -/
theorem ofReal_entry_sq_le {M : Matrix (Fin d) (Fin d) ℝ} {G : ℝ} (hG : ‖M‖ ≤ G) (i j : Fin d) :
    ENNReal.ofReal (M i j ^ 2) ≤ ENNReal.ofReal G ^ 2 := by
  rw [← ENNReal.ofReal_pow ((norm_nonneg M).trans hG)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc M i j ^ 2 ≤ ∑ i', M i' j ^ 2 :=
        Finset.single_le_sum (f := fun i' => M i' j ^ 2) (fun _ _ => sq_nonneg _)
          (Finset.mem_univ i)
    _ ≤ ‖M‖ ^ 2 := sum_sq_column_le_opNorm_sq M j
    _ ≤ G ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hG 2

/-- **Variance of the average over the children, for an entry.** The case `φ = f - κ` of
`child_average_variance`, for `f` measurable with `E f = κ`, if the second moment of `f - κ` at
`□_ℓ` is controlled by an `ℝ≥0∞`-valued function `g` of finite integral. -/
theorem child_average_variance_centred {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {c : Ω → Edge d → ℝ} (hc : ∀ ω e, 0 < c ω e)
    (hcm : ∀ e, Measurable fun ω => c ω e) {R : ℝ} (hst : IsEdgeShiftStationary (μ.map c))
    (hfr : FiniteRange R μ c) {ℓ k : ℕ} (hR : R < (3 : ℝ) ^ ℓ)
    {f : (Fin d → Fin d → ℝ) × (Fin d → Fin d → ℝ) → ℝ} (hf : Measurable f) {κ : ℝ}
    (hκ : ∫ ω, f (coarsePair (c ω) (hc ω) 0 (3 ^ ℓ)) ∂μ = κ) {g : Ω → ℝ≥0∞}
    (hdom : ∀ ω, ENNReal.ofReal ((f (coarsePair (c ω) (hc ω) 0 (3 ^ ℓ)) - κ) ^ 2) ≤ g ω)
    (hg : ∫⁻ ω, g ω ∂μ ≠ ⊤) :
    ∫⁻ ω, ENNReal.ofReal ((((3 : ℝ) ^ (d * (k - ℓ)))⁻¹ *
        ∑ y ∈ Fintype.piFinset fun _ : Fin d => Finset.range (3 ^ (k - ℓ)),
          (f (coarsePair (c ω) (hc ω) (fun i => (3 ^ ℓ * y i : ℤ)) (3 ^ ℓ)) - κ)) ^ 2) ∂μ ≤
      ENNReal.ofReal (3 ^ d * ((3 : ℝ) ^ (d * (k - ℓ)))⁻¹) *
        ∫⁻ ω, ENNReal.ofReal ((f (coarsePair (c ω) (hc ω) 0 (3 ^ ℓ)) - κ) ^ 2) ∂μ := by
  have hφ : Measurable fun p => f p - κ := hf.sub_const κ
  have hm0 : Measurable fun ω => f (coarsePair (c ω) (hc ω) 0 (3 ^ ℓ)) :=
    hf.comp (measurable_coarsePair hcm hc 0 (3 ^ ℓ))
  have hmem : MemLp (fun ω => f (coarsePair (c ω) (hc ω) 0 (3 ^ ℓ)) - κ) 2 μ := by
    refine (memLp_two_iff_integrable_sq (hm0.sub_const κ).aestronglyMeasurable).2 ?_
    refine (lintegral_ofReal_ne_top_iff_integrable
      ((hm0.sub_const κ).pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)).1 ?_
    exact ne_top_of_le_ne_top hg (lintegral_mono hdom)
  have hint : Integrable (fun ω => f (coarsePair (c ω) (hc ω) 0 (3 ^ ℓ))) μ := by
    have h := (hmem.integrable one_le_two).add (integrable_const κ)
    exact h.congr (Filter.Eventually.of_forall fun ω => by simp)
  have hmean : ∫ ω, (f (coarsePair (c ω) (hc ω) 0 (3 ^ ℓ)) - κ) ∂μ = 0 := by
    rw [integral_sub hint (integrable_const κ), hκ]
    simp
  exact child_average_variance hc hcm hst hfr hR (φ := fun p => f p - κ) hφ hmem hmean

/-- **Concentration of the block averages** (`(e:FR-conc)`, in the `L²` form that the proof
of `p:finite-range` uses through `(e:FR-var)` and `(e:FR-fluct)`). If `3^ℓ > R`, the children
`3^ℓ y + □_ℓ` of `□_k` with `‖y - y'‖_∞ ≥ 2` are independent, so the covariance of their
matrices vanishes; the other pairs number at most `3^d N` (`N = 3^{d(k-ℓ)}`) and have covariance
at most the variance by Cauchy–Schwarz and the stationarity (identical laws). Hence
`E‖S_{k,ℓ} - X̄_ℓ‖² ≤ d 3^d N⁻¹ E‖X_ℓ - X̄_ℓ‖²` (Frobenius norm `≤ √d` times operator norm),
and `max(x, y)² ≤ x² + y²`. The inequality is in `ℝ≥0∞`: if the right side is infinite there is
nothing to prove; otherwise the entries are `L²`, hence integrable, and `ha, hb` are genuine
means. Uses `iIndepFun_coarse_of_far` and `lintegral_coarse_shift`. -/
theorem block_average_variance {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {c : Ω → Edge d → ℝ} (hc : ∀ ω e, 0 < c ω e)
    (hcm : ∀ e, Measurable fun ω => c ω e) {R : ℝ} (hst : IsEdgeShiftStationary (μ.map c))
    (hfr : FiniteRange R μ c) {a b : ℕ → ℝ}
    (hab : ∀ n i j, ∫ ω, triadicA c hc n ω i j ∂μ = a n * (1 : Matrix (Fin d) (Fin d) ℝ) i j ∧
      ∫ ω, triadicB c hc n ω i j ∂μ = b n * (1 : Matrix (Fin d) (Fin d) ℝ) i j)
    {ℓ k : ℕ} (hR : R < (3 : ℝ) ^ ℓ) :
    ∫⁻ ω, ENNReal.ofReal (max
        ‖childAvgA (c ω) (hc ω) ℓ k - a ℓ • (1 : Matrix (Fin d) (Fin d) ℝ)‖
        ‖childAvgB (c ω) (hc ω) ℓ k - b ℓ • (1 : Matrix (Fin d) (Fin d) ℝ)‖) ^ 2 ∂μ ≤
      ENNReal.ofReal (2 * d * 3 ^ d * ((3 : ℝ) ^ (d * (k - ℓ)))⁻¹) *
        coarseDeviation μ c hc a b ℓ := by
  classical
  by_cases hd : d = 0
  · subst hd
    have h0 : ∀ M : Matrix (Fin 0) (Fin 0) ℝ, ‖M‖ = 0 := fun M => by
      rw [Subsingleton.elim M 0, norm_zero]
    simp [h0]
  have hdpos : 0 < d := Nat.pos_of_ne_zero hd
  set N : ℝ := (3 : ℝ) ^ (d * (k - ℓ)) with hN
  have hNpos : 0 < N := by positivity
  by_cases hvtop : coarseDeviation μ c hc a b ℓ = ⊤
  · rw [hvtop, ENNReal.mul_top]
    · exact le_top
    · exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  set G : Ω → ℝ := fun ω => max ‖triadicA c hc ℓ ω - a ℓ • (1 : Matrix (Fin d) (Fin d) ℝ)‖
    ‖triadicB c hc ℓ ω - b ℓ • (1 : Matrix (Fin d) (Fin d) ℝ)‖ with hG
  have hvG : coarseDeviation μ c hc a b ℓ = ∫⁻ ω, ENNReal.ofReal (G ω) ^ 2 ∂μ := rfl
  have hgtop : ∫⁻ ω, ENNReal.ofReal (G ω) ^ 2 ∂μ ≠ ⊤ := hvG ▸ hvtop
  have hA : ∀ i j, ∫⁻ ω, ENNReal.ofReal (((childAvgA (c ω) (hc ω) ℓ k -
        a ℓ • (1 : Matrix (Fin d) (Fin d) ℝ)) i j) ^ 2) ∂μ ≤
      ENNReal.ofReal (3 ^ d * N⁻¹) * ∫⁻ ω, ENNReal.ofReal (((triadicA c hc ℓ ω -
        a ℓ • (1 : Matrix (Fin d) (Fin d) ℝ)) i j) ^ 2) ∂μ := by
    intro i j
    have hf : Measurable fun p : (Fin d → Fin d → ℝ) × (Fin d → Fin d → ℝ) => p.1 i j :=
      (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_fst)
    have h := child_average_variance_centred hc hcm hst hfr hR (k := k) hf
      (κ := a ℓ * (1 : Matrix (Fin d) (Fin d) ℝ) i j) (hab ℓ i j).1
      (g := fun ω => ENNReal.ofReal (G ω) ^ 2)
      (fun ω => ofReal_entry_sq_le (le_max_left _ _) i j) hgtop
    simp only [childAvgA_sub_smul_one_apply]
    exact h
  have hB : ∀ i j, ∫⁻ ω, ENNReal.ofReal (((childAvgB (c ω) (hc ω) ℓ k -
        b ℓ • (1 : Matrix (Fin d) (Fin d) ℝ)) i j) ^ 2) ∂μ ≤
      ENNReal.ofReal (3 ^ d * N⁻¹) * ∫⁻ ω, ENNReal.ofReal (((triadicB c hc ℓ ω -
        b ℓ • (1 : Matrix (Fin d) (Fin d) ℝ)) i j) ^ 2) ∂μ := by
    intro i j
    have hf : Measurable fun p : (Fin d → Fin d → ℝ) × (Fin d → Fin d → ℝ) => p.2 i j :=
      (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_snd)
    have h := child_average_variance_centred hc hcm hst hfr hR (k := k) hf
      (κ := b ℓ * (1 : Matrix (Fin d) (Fin d) ℝ) i j) (hab ℓ i j).2
      (g := fun ω => ENNReal.ofReal (G ω) ^ 2)
      (fun ω => ofReal_entry_sq_le (le_max_right _ _) i j) hgtop
    simp only [childAvgB_sub_smul_one_apply]
    exact h
  have hEAm : ∀ i j, Measurable fun ω => ENNReal.ofReal (((childAvgA (c ω) (hc ω) ℓ k -
      a ℓ • (1 : Matrix (Fin d) (Fin d) ℝ)) i j) ^ 2) := by
    intro i j
    simp only [childAvgA_sub_smul_one_apply]
    exact ENNReal.measurable_ofReal.comp (((Finset.measurable_sum _ fun y _ =>
      (measurable_coarseA_cube hcm hc _ _ i j).sub_const _).const_mul _).pow_const 2)
  have hEBm : ∀ i j, Measurable fun ω => ENNReal.ofReal (((childAvgB (c ω) (hc ω) ℓ k -
      b ℓ • (1 : Matrix (Fin d) (Fin d) ℝ)) i j) ^ 2) := by
    intro i j
    simp only [childAvgB_sub_smul_one_apply]
    exact ENNReal.measurable_ofReal.comp (((Finset.measurable_sum _ fun y _ =>
      (measurable_coarseB_cube hcm hc _ _ i j).sub_const _).const_mul _).pow_const 2)
  have hXAm : ∀ i j, Measurable fun ω => ENNReal.ofReal (((triadicA c hc ℓ ω -
      a ℓ • (1 : Matrix (Fin d) (Fin d) ℝ)) i j) ^ 2) := fun i j =>
    ENNReal.measurable_ofReal.comp (((measurable_coarseA_cube hcm hc 0 (3 ^ ℓ) i j).sub_const
      _).pow_const 2)
  have hXBm : ∀ i j, Measurable fun ω => ENNReal.ofReal (((triadicB c hc ℓ ω -
      b ℓ • (1 : Matrix (Fin d) (Fin d) ℝ)) i j) ^ 2) := fun i j =>
    ENNReal.measurable_ofReal.comp (((measurable_coarseB_cube hcm hc 0 (3 ^ ℓ) i j).sub_const
      _).pow_const 2)
  have hEpair : ∀ i j, Measurable fun ω => ENNReal.ofReal (((childAvgA (c ω) (hc ω) ℓ k -
        a ℓ • (1 : Matrix (Fin d) (Fin d) ℝ)) i j) ^ 2) +
      ENNReal.ofReal (((childAvgB (c ω) (hc ω) ℓ k -
        b ℓ • (1 : Matrix (Fin d) (Fin d) ℝ)) i j) ^ 2) := fun i j => (hEAm i j).add (hEBm i j)
  have hEsum : ∀ i, Measurable fun ω => ∑ j, (ENNReal.ofReal (((childAvgA (c ω) (hc ω) ℓ k -
        a ℓ • (1 : Matrix (Fin d) (Fin d) ℝ)) i j) ^ 2) +
      ENNReal.ofReal (((childAvgB (c ω) (hc ω) ℓ k -
        b ℓ • (1 : Matrix (Fin d) (Fin d) ℝ)) i j) ^ 2)) := fun i =>
    Finset.measurable_sum _ fun j _ => hEpair i j
  have hXpair : ∀ i j, Measurable fun ω => ENNReal.ofReal (((triadicA c hc ℓ ω -
        a ℓ • (1 : Matrix (Fin d) (Fin d) ℝ)) i j) ^ 2) +
      ENNReal.ofReal (((triadicB c hc ℓ ω -
        b ℓ • (1 : Matrix (Fin d) (Fin d) ℝ)) i j) ^ 2) := fun i j => (hXAm i j).add (hXBm i j)
  have hXsum : ∀ i, Measurable fun ω => ∑ j, (ENNReal.ofReal (((triadicA c hc ℓ ω -
        a ℓ • (1 : Matrix (Fin d) (Fin d) ℝ)) i j) ^ 2) +
      ENNReal.ofReal (((triadicB c hc ℓ ω -
        b ℓ • (1 : Matrix (Fin d) (Fin d) ℝ)) i j) ^ 2)) := fun i =>
    Finset.measurable_sum _ fun j _ => hXpair i j
  calc ∫⁻ ω, ENNReal.ofReal (max
        ‖childAvgA (c ω) (hc ω) ℓ k - a ℓ • (1 : Matrix (Fin d) (Fin d) ℝ)‖
        ‖childAvgB (c ω) (hc ω) ℓ k - b ℓ • (1 : Matrix (Fin d) (Fin d) ℝ)‖) ^ 2 ∂μ
      ≤ ∫⁻ ω, ∑ i, ∑ j, (ENNReal.ofReal (((childAvgA (c ω) (hc ω) ℓ k -
          a ℓ • (1 : Matrix (Fin d) (Fin d) ℝ)) i j) ^ 2) +
        ENNReal.ofReal (((childAvgB (c ω) (hc ω) ℓ k -
          b ℓ • (1 : Matrix (Fin d) (Fin d) ℝ)) i j) ^ 2)) ∂μ :=
        lintegral_mono fun ω => ofReal_max_opNorm_sq_le_sum _ _
    _ = ∑ i, ∑ j, (∫⁻ ω, ENNReal.ofReal (((childAvgA (c ω) (hc ω) ℓ k -
          a ℓ • (1 : Matrix (Fin d) (Fin d) ℝ)) i j) ^ 2) ∂μ +
        ∫⁻ ω, ENNReal.ofReal (((childAvgB (c ω) (hc ω) ℓ k -
          b ℓ • (1 : Matrix (Fin d) (Fin d) ℝ)) i j) ^ 2) ∂μ) := by
        rw [lintegral_finsetSum _ fun i _ => hEsum i]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [lintegral_finsetSum _ fun j _ => hEpair i j]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [lintegral_add_left (hEAm i j)]
    _ ≤ ∑ i, ∑ j, (ENNReal.ofReal (3 ^ d * N⁻¹) * ∫⁻ ω, ENNReal.ofReal (((triadicA c hc ℓ ω -
          a ℓ • (1 : Matrix (Fin d) (Fin d) ℝ)) i j) ^ 2) ∂μ +
        ENNReal.ofReal (3 ^ d * N⁻¹) * ∫⁻ ω, ENNReal.ofReal (((triadicB c hc ℓ ω -
          b ℓ • (1 : Matrix (Fin d) (Fin d) ℝ)) i j) ^ 2) ∂μ) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => add_le_add (hA i j) (hB i j)
    _ = ENNReal.ofReal (3 ^ d * N⁻¹) * ∫⁻ ω, ∑ i, ∑ j, (ENNReal.ofReal (((triadicA c hc ℓ ω -
          a ℓ • (1 : Matrix (Fin d) (Fin d) ℝ)) i j) ^ 2) +
        ENNReal.ofReal (((triadicB c hc ℓ ω -
          b ℓ • (1 : Matrix (Fin d) (Fin d) ℝ)) i j) ^ 2)) ∂μ := by
        rw [lintegral_finsetSum _ fun i _ => hXsum i, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [lintegral_finsetSum _ fun j _ => hXpair i j, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [lintegral_add_left (hXAm i j), mul_add]
    _ ≤ ENNReal.ofReal (3 ^ d * N⁻¹) * ∫⁻ ω, ENNReal.ofReal (2 * d) *
          ENNReal.ofReal (G ω) ^ 2 ∂μ :=
        mul_le_mul_right (lintegral_mono fun ω => sum_ofReal_sq_entries_le _ _) _
    _ = ENNReal.ofReal (3 ^ d * N⁻¹) * (ENNReal.ofReal (2 * d) *
          coarseDeviation μ c hc a b ℓ) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        rfl
    _ = ENNReal.ofReal (2 * d * 3 ^ d * N⁻¹) * coarseDeviation μ c hc a b ℓ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        ring

end LatticeHC

end
