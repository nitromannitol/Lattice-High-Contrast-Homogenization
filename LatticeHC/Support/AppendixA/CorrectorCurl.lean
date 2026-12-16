import LatticeHC.Model
import LatticeHC.Support.AppendixA.CoarseDefs
import LatticeHC.Support.AppendixA.CoarseDuality
import LatticeHC.Support.AppendixA.CoarseFirstRecursion
import LatticeHC.Support.AppendixA.CoarseGeometricDecay
import LatticeHC.Support.AppendixA.CoarseMeasurable
import LatticeHC.Support.AppendixA.CoarseMomentBounds
import LatticeHC.Support.AppendixA.CoarseMomentFacts
import LatticeHC.Support.AppendixA.CoarsePermute
import LatticeHC.Support.AppendixA.CoarseReflect
import LatticeHC.Support.AppendixA.CoarseRestrictMeasurable
import LatticeHC.Support.AppendixA.CoarseSandwichNorm
import LatticeHC.Support.AppendixA.CoarseScaling
import LatticeHC.Support.AppendixA.CoarseSideRate
import LatticeHC.Support.AppendixA.CoarseTranslate
import LatticeHC.Support.AppendixA.CoefficientUpper
import LatticeHC.Support.AppendixA.CoefficientUpperB
import LatticeHC.Support.AppendixA.CorrectorField
import LatticeHC.Support.AppendixA.CubeTiling
import LatticeHC.Support.AppendixA.DiffusivityIdentification
import LatticeHC.Support.AppendixA.ExpectedCubeForms
import LatticeHC.Support.AppendixA.FaceWeight
import LatticeHC.Support.AppendixA.FiniteRangeTransfer
import LatticeHC.Support.AppendixA.HarmonicCoordinate
import LatticeHC.Support.AppendixA.HypMoments
import LatticeHC.Support.AppendixA.MeanProduct
import LatticeHC.Support.AppendixA.Sandwich

/-!
# The corrector field is curl-free

The corrector field has zero discrete curl almost surely (proof of `l:diffusivity`): the
`L²` classes whose unweighted field is curl-free form a closed subspace containing the constants and
the gradients of bounded functions, because the translations commute and `L²` limits have almost
surely convergent subsequences.
-/

open MeasureTheory ProbabilityTheory Filter Topology LatticeProb Matrix
open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace LatticeHC

variable {d : ℕ}

section CurlClosure

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A lattice action is measure preserving, one translation at a time. -/
lemma latticeAction_measurePreserving (τ : LatticeAction d μ) (x : Site d) :
    MeasurePreserving (τ.act x) μ μ :=
  ⟨τ.measurable_act x, τ.map_act x⟩

/-- The unweighted coordinate `H_j / √c_{0,j}` of a vector field `H`. -/
def unweightedCoord (c : Ω → Edge d → ℝ) (H : Ω → EuclideanSpace ℝ (Fin d)) (j : Fin d)
    (ω : Ω) : ℝ :=
  H ω j * (Real.sqrt (c ω (0, j)))⁻¹

/-- The unweighted field `(H_j / √c_{0,j})_j` of `H` has zero discrete curl almost surely. -/
def HasZeroCurl (τ : LatticeAction d μ) (c : Ω → Edge d → ℝ)
    (H : Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ i j : Fin d, ∀ᵐ ω ∂μ,
    unweightedCoord c H j (τ.act (unit i) ω) - unweightedCoord c H j ω =
      unweightedCoord c H i (τ.act (unit j) ω) - unweightedCoord c H i ω

omit [MeasurableSpace Ω] in
/-- The unweighted coordinate is additive in the field. -/
lemma unweightedCoord_add (c : Ω → Edge d → ℝ) (H H' : Ω → EuclideanSpace ℝ (Fin d))
    (j : Fin d) (ω : Ω) :
    unweightedCoord c (H + H') j ω = unweightedCoord c H j ω + unweightedCoord c H' j ω := by
  simp [unweightedCoord, add_mul]

omit [MeasurableSpace Ω] in
/-- The unweighted coordinate is homogeneous in the field. -/
lemma unweightedCoord_smul (c : Ω → Edge d → ℝ) (a : ℝ) (H : Ω → EuclideanSpace ℝ (Fin d))
    (j : Fin d) (ω : Ω) :
    unweightedCoord c (a • H) j ω = a * unweightedCoord c H j ω := by
  simp [unweightedCoord, mul_assoc]

omit [MeasurableSpace Ω] in
/-- The unweighted coordinate of the zero field vanishes. -/
lemma unweightedCoord_zero (c : Ω → Edge d → ℝ) (j : Fin d) (ω : Ω) :
    unweightedCoord c (0 : Ω → EuclideanSpace ℝ (Fin d)) j ω = 0 := by
  simp [unweightedCoord]

omit [MeasurableSpace Ω] in
/-- The unweighted coordinate of the weighted embedding of `F` is `F_j`, since `c > 0`. -/
lemma unweightedCoord_sqrtWeighted {c : Ω → Edge d → ℝ} (hc : ∀ ω e, 0 < c ω e)
    (F : Ω → Fin d → ℝ) (j : Fin d) (ω : Ω) :
    unweightedCoord c (sqrtWeighted c F) j ω = F ω j := by
  have h : Real.sqrt (c ω (0, j)) ≠ 0 := (Real.sqrt_pos.2 (hc ω _)).ne'
  simp only [unweightedCoord, sqrtWeighted, WithLp.ofLp_toLp]
  field_simp

/-- The zero-curl property is invariant under almost-everywhere equality of fields. -/
lemma HasZeroCurl.congr {τ : LatticeAction d μ} {c : Ω → Edge d → ℝ}
    {H H' : Ω → EuclideanSpace ℝ (Fin d)} (h : HasZeroCurl τ c H) (hH : H =ᵐ[μ] H') :
    HasZeroCurl τ c H' := by
  intro i j
  have hi : ∀ x : Site d, ∀ᵐ ω ∂μ, H (τ.act x ω) = H' (τ.act x ω) := fun x =>
    (latticeAction_measurePreserving τ x).quasiMeasurePreserving.ae hH
  filter_upwards [h i j, hH, hi (unit i), hi (unit j)] with ω h1 h2 h3 h4
  simp only [unweightedCoord, ← h2, ← h3, ← h4]
  exact h1

/-- The zero-curl property is stable under sums. -/
lemma HasZeroCurl.add {τ : LatticeAction d μ} {c : Ω → Edge d → ℝ}
    {H H' : Ω → EuclideanSpace ℝ (Fin d)} (h : HasZeroCurl τ c H) (h' : HasZeroCurl τ c H') :
    HasZeroCurl τ c (H + H') := by
  intro i j
  filter_upwards [h i j, h' i j] with ω h1 h2
  simp only [unweightedCoord_add]
  linarith

/-- The zero-curl property is stable under scalar multiples. -/
lemma HasZeroCurl.smul {τ : LatticeAction d μ} {c : Ω → Edge d → ℝ}
    {H : Ω → EuclideanSpace ℝ (Fin d)} (a : ℝ) (h : HasZeroCurl τ c H) :
    HasZeroCurl τ c (a • H) := by
  intro i j
  filter_upwards [h i j] with ω h1
  simp only [unweightedCoord_smul]
  linear_combination a * h1

/-- The zero-curl property holds for the zero field. -/
lemma hasZeroCurl_zero (τ : LatticeAction d μ) (c : Ω → Edge d → ℝ) :
    HasZeroCurl τ c (0 : Ω → EuclideanSpace ℝ (Fin d)) := by
  intro i j
  filter_upwards with ω
  simp only [unweightedCoord_zero]

/-- The classes in `L²(Ω; ℝ^d)` whose unweighted field has zero discrete curl form a
submodule. -/
def zeroCurlSubmodule (τ : LatticeAction d μ) (c : Ω → Edge d → ℝ) :
    Submodule ℝ (Lp (EuclideanSpace ℝ (Fin d)) 2 μ) where
  carrier := {H | HasZeroCurl τ c H}
  add_mem' {H H'} h h' := (HasZeroCurl.add h h').congr (Lp.coeFn_add H H').symm
  zero_mem' := (hasZeroCurl_zero τ c).congr (Lp.coeFn_zero _ _ _).symm
  smul_mem' a {H} h := (HasZeroCurl.smul a h).congr (Lp.coeFn_smul a H).symm

/-- The zero-curl classes are closed in `L²(Ω; ℝ^d)`: `L²` limits have almost surely convergent
subsequences, and composition with the measure preserving translations preserves that. -/
lemma isClosed_zeroCurlSubmodule (τ : LatticeAction d μ) (c : Ω → Edge d → ℝ) :
    IsClosed (zeroCurlSubmodule τ c : Set (Lp (EuclideanSpace ℝ (Fin d)) 2 μ)) := by
  refine IsSeqClosed.isClosed ?_
  intro Hn H hHn hlim
  obtain ⟨ns, -, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  intro i j
  have hall : ∀ x : Site d, ∀ᵐ ω ∂μ,
      Tendsto (fun k => (Hn (ns k) : Ω → EuclideanSpace ℝ (Fin d)) (τ.act x ω)) atTop
        (𝓝 ((H : Ω → EuclideanSpace ℝ (Fin d)) (τ.act x ω))) := fun x =>
    (latticeAction_measurePreserving τ x).quasiMeasurePreserving.ae hae
  have hn : ∀ᵐ ω ∂μ, ∀ k, unweightedCoord c (Hn (ns k)) j (τ.act (unit i) ω) -
      unweightedCoord c (Hn (ns k)) j ω = unweightedCoord c (Hn (ns k)) i (τ.act (unit j) ω) -
      unweightedCoord c (Hn (ns k)) i ω := by
    rw [ae_all_iff]
    exact fun k => hHn (ns k) i j
  filter_upwards [hae, hall (unit i), hall (unit j), hn] with ω h0 h1 h2 h3
  have key : ∀ (x : Ω) (m : Fin d),
      Tendsto (fun k => (Hn (ns k) : Ω → EuclideanSpace ℝ (Fin d)) x) atTop
        (𝓝 ((H : Ω → EuclideanSpace ℝ (Fin d)) x)) →
      Tendsto (fun k => unweightedCoord c (Hn (ns k)) m x) atTop
        (𝓝 (unweightedCoord c H m x)) := fun x m hx =>
    (((PiLp.continuous_apply 2 _ m).tendsto _).comp hx).mul_const _
  have hL := ((key _ j h1).sub (key _ j h0)).congr h3
  exact tendsto_nhds_unique hL ((key _ i h2).sub (key _ i h0))

/-- The gradient fields `(√c_{0,j} ∇_j φ)_j` have zero curl. -/
lemma hasZeroCurl_sqrtWeighted_grad (τ : LatticeAction d μ) {c : Ω → Edge d → ℝ}
    (hc : ∀ ω e, 0 < c ω e) (φ : Ω → ℝ) :
    HasZeroCurl τ c (sqrtWeighted c (stationaryGrad τ φ)) := by
  intro i j
  filter_upwards with ω
  simp only [unweightedCoord_sqrtWeighted hc, stationaryGrad]
  have hcomm : τ.act (unit j) (τ.act (unit i) ω) = τ.act (unit i) (τ.act (unit j) ω) := by
    rw [← τ.act_add, ← τ.act_add, add_comm]
  rw [hcomm]
  ring

/-- The constant fields `(√c_{0,j} p_j)_j` have zero curl. -/
lemma hasZeroCurl_sqrtWeighted_const (τ : LatticeAction d μ) {c : Ω → Edge d → ℝ}
    (hc : ∀ ω e, 0 < c ω e) (p : Fin d → ℝ) :
    HasZeroCurl τ c (sqrtWeighted c fun _ => p) := by
  intro i j
  filter_upwards with ω
  simp only [unweightedCoord_sqrtWeighted hc]
  ring

/-- The corrector class `G = (Id - Π) p` has unweighted field of zero discrete curl. -/
lemma correctedField_mem_zeroCurlSubmodule
    [IsProbabilityMeasure μ]
    (τ : LatticeAction d μ) {c : Ω → Edge d → ℝ} (hc : ∀ ω e, 0 < c ω e)
    (hcm : ∀ e, Measurable fun ω => c ω e) (hint : ∀ j, Integrable (fun ω => c ω (0, j)) μ)
    (p : Fin d → ℝ) :
    correctedField τ c hcm hint p ∈ zeroCurlSubmodule τ c := by
  have hgen : (Submodule.span ℝ {G | ∃ (φ : Ω → ℝ) (hφ : Measurable φ)
      (hb : ∃ C, ∀ ω, |φ ω| ≤ C),
      G = (memLp_sqrtWeighted_grad τ hcm hint hφ hb).toLp _}) ≤ zeroCurlSubmodule τ c := by
    rw [Submodule.span_le]
    rintro G ⟨φ, hφ, hb, rfl⟩
    exact (hasZeroCurl_sqrtWeighted_grad τ hc φ).congr (MemLp.coeFn_toLp _).symm
  have hgrad : gradientSubspace τ c hcm hint ≤ zeroCurlSubmodule τ c :=
    Submodule.topologicalClosure_minimal _ hgen (isClosed_zeroCurlSubmodule τ c)
  have hconst : (memLp_sqrtWeighted_const hcm hint p).toLp _ ∈ zeroCurlSubmodule τ c :=
    (hasZeroCurl_sqrtWeighted_const τ hc p).congr (MemLp.coeFn_toLp _).symm
  exact Submodule.sub_mem _ hconst
    (hgrad (Submodule.starProjection_apply_mem _ _))

end CurlClosure

/-- **The corrector field has zero discrete curl** (proof of `l:diffusivity`):
`F_j ∘ τ_{e_i} - F_j` is symmetric in `i, j`, almost surely. Route: true for `p` constant and for
the gradient field `(φ ∘ τ_{e_j} - φ)_j` of a bounded `φ` (`act_add`, `add_comm`); `L²` limits of
fields (subsequence converging almost surely; composition with the measure preserving `τ_{e_i}`,
`map_act`; `c > 0` to pass from `G` to `F`) preserve it. -/
theorem corrector_curl
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (τ : LatticeAction d μ) {c : Ω → Edge d → ℝ} (hc : ∀ ω e, 0 < c ω e)
    (hcm : ∀ e, Measurable fun ω => c ω e) (hint : ∀ j, Integrable (fun ω => c ω (0, j)) μ)
    (p : Fin d → ℝ)
    {F : Ω → Fin d → ℝ}
    (hF : ∀ j, (fun ω => Real.sqrt (c ω (0, j)) * F ω j) =ᵐ[μ]
      fun ω => (correctedField τ c hcm hint p : Ω → EuclideanSpace ℝ (Fin d)) ω j) :
    ∀ i j : Fin d, ∀ᵐ ω ∂μ,
      F (τ.act (unit i) ω) j - F ω j = F (τ.act (unit j) ω) i - F ω i := by
  intro i j
  have hG := correctedField_mem_zeroCurlSubmodule τ hc hcm hint p i j
  have hFG : ∀ k, ∀ᵐ ω ∂μ, F ω k = unweightedCoord c
      (correctedField τ c hcm hint p : Ω → EuclideanSpace ℝ (Fin d)) k ω := by
    intro k
    filter_upwards [hF k] with ω h
    have hne : Real.sqrt (c ω (0, k)) ≠ 0 := (Real.sqrt_pos.2 (hc ω _)).ne'
    rw [unweightedCoord, ← h]
    field_simp
  have hFGx : ∀ (x : Site d) (k : Fin d), ∀ᵐ ω ∂μ, F (τ.act x ω) k = unweightedCoord c
      (correctedField τ c hcm hint p : Ω → EuclideanSpace ℝ (Fin d)) k (τ.act x ω) :=
    fun x k => (latticeAction_measurePreserving τ x).quasiMeasurePreserving.ae (hFG k)
  filter_upwards [hG, hFG j, hFG i, hFGx (unit i) j, hFGx (unit j) i] with ω h h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  exact h

end LatticeHC

end
