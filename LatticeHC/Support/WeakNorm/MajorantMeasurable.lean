import LatticeHC.Support.AppendixA.CoarseLaw
import LatticeHC.Support.WeakNorm.CutoffLowerMean
import LatticeHC.Support.WeakNorm.ScaleMajorant

/-!
# Measurability of the coarse majorants

The coarse majorants of the scale sums and the linear lower bound of the cutoff energy are
measurable functions of the environment, being finite combinations (sums, products, suprema,
inverses) of entries of coarse matrices and of conductances.
-/

open LatticeProb Matrix Finset MeasureTheory

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- The finite supremum of measurable `NNReal`-valued functions is measurable. -/
theorem measurable_finset_sup_nnreal {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} (s : Finset ι)
    {f : ι → Ω → NNReal} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable fun ω => s.sup fun i => f i ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sup_insert]
    exact (hf a (mem_insert_self a s)).sup (ih fun i hi => hf i (mem_insert_of_mem hi))

/-- A matrix-vector product with measurable entries is measurable coordinatewise. -/
theorem measurable_mulVec_apply {Ω : Type*} [MeasurableSpace Ω]
    {M : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hM : ∀ i j, Measurable fun ω => M ω i j) {v : Ω → Fin d → ℝ}
    (hv : ∀ j, Measurable fun ω => v ω j) (i : Fin d) :
    Measurable fun ω => (M ω *ᵥ v ω) i := by
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum _ fun j _ => (hM i j).mul (hv j)

/-- A dot product of vectors with measurable coordinates is measurable. -/
theorem measurable_dotProduct_apply {Ω : Type*} [MeasurableSpace Ω] {f g : Ω → Fin d → ℝ}
    (hf : ∀ i, Measurable fun ω => f ω i) (hg : ∀ i, Measurable fun ω => g ω i) :
    Measurable fun ω => f ω ⬝ᵥ g ω := by
  simp only [dotProduct]
  exact Finset.measurable_sum _ fun i _ => (hf i).mul (hg i)

/-- The trace of a matrix with measurable entries is measurable. -/
theorem measurable_trace_apply {Ω : Type*} [MeasurableSpace Ω]
    {M : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hM : ∀ i j, Measurable fun ω => M ω i j) : Measurable fun ω => (M ω).trace := by
  simp only [Matrix.trace, Matrix.diag]
  exact Finset.measurable_sum _ fun i _ => hM i i

section Coarse

variable {Ω : Type*} [MeasurableSpace Ω] {c : Ω → Edge d → ℝ}

/-- The value `J(□, p, q)` of a cube is measurable in the environment. -/
theorem measurable_jValue_cube (hcm : ∀ e, Measurable fun ω => c ω e)
    (hc : ∀ ω e, 0 < c ω e) (z : Site d) (L : ℕ) (p q : Fin d → ℝ) :
    Measurable fun ω => jValue (c ω) z L (fun e _ => hc ω e) p q := by
  have hA := measurable_coarseA_cube hcm hc z L
  have hB := measurable_coarseB_cube hcm hc z L
  unfold jValue
  refine Measurable.sub (Measurable.div_const (Measurable.add ?_ ?_) _) ?_
  · exact measurable_dotProduct_apply (fun i => measurable_const)
      (measurable_mulVec_apply hA fun j => measurable_const)
  · exact measurable_dotProduct_apply (fun i => measurable_const)
      (measurable_mulVec_apply hB fun j => measurable_const)
  · exact measurable_const

/-- The largest trace of `B_Q` over the subcubes of scale `k` is measurable in the environment. -/
theorem measurable_maxTraceB (hcm : ∀ e, Measurable fun ω => c ω e)
    (hc : ∀ ω e, 0 < c ω e) (n k : ℕ) :
    Measurable fun ω => maxTraceB (c ω) (hc ω) n k := by
  unfold maxTraceB
  refine Measurable.coe_nnreal_real (measurable_finset_sup_nnreal _ fun y _ => ?_)
  exact Measurable.real_toNNReal (measurable_trace_apply
    (measurable_coarseB_cube hcm hc (triadicCorner 0 k y) (3 ^ k)))

/-- The largest trace of `A_Q` over the subcubes of scale `k` is measurable in the environment. -/
theorem measurable_maxTraceA (hcm : ∀ e, Measurable fun ω => c ω e)
    (hc : ∀ ω e, 0 < c ω e) (n k : ℕ) :
    Measurable fun ω => maxTraceA (c ω) (hc ω) n k := by
  unfold maxTraceA
  refine Measurable.coe_nnreal_real (measurable_finset_sup_nnreal _ fun y _ => ?_)
  exact Measurable.real_toNNReal (measurable_trace_apply
    (measurable_coarseA_cube hcm hc (triadicCorner 0 k y) (3 ^ k)))

/-- The additivity defect of the `J` values is measurable in the environment. -/
theorem measurable_jDefect (hcm : ∀ e, Measurable fun ω => c ω e)
    (hc : ∀ ω e, 0 < c ω e) (n k : ℕ) (p q : Fin d → ℝ) :
    Measurable fun ω => jDefect (c ω) (hc ω) n k p q := by
  unfold jDefect
  exact Measurable.sub (measurable_const.mul (Finset.measurable_sum _ fun y _ =>
    measurable_jValue_cube hcm hc _ _ p q)) (measurable_jValue_cube hcm hc _ _ p q)

end Coarse

/-- **The coarse majorants and the linear lower bound are measurable in the environment**: they are
built by finitely many sums, products, suprema and inverses from the entries of coarse matrices
(`measurable_coarseA_cube`, `measurable_coarseB_cube`) and from the conductances. -/
theorem measurable_majorants {Ω : Type*} [MeasurableSpace Ω] {c : Ω → Edge d → ℝ}
    (hc : ∀ ω e, 0 < c ω e) (hcm : ∀ e, Measurable fun ω => c ω e) (n : ℕ)
    (p q : Fin d → ℝ) :
    (Measurable fun ω => gradMajorant (c ω) (hc ω) n p q) ∧
      Measurable fun ω => fluxMajorant (c ω) (hc ω) n p q := by
  constructor
  · unfold gradMajorant
    refine Measurable.add (Finset.measurable_sum _ fun k _ => ?_) ?_
    · refine Measurable.div_const (Measurable.add ?_ ?_) _
      · refine measurable_const.mul (measurable_const.mul (Finset.measurable_sum _ fun y _ => ?_))
        have hv : ∀ i, Measurable fun ω =>
            (coarseB (c ω) (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc ω e) *ᵥ q - p) i := by
          intro i
          simp only [Pi.sub_apply]
          have hm := measurable_mulVec_apply (v := fun _ => q)
            (measurable_coarseB_cube hcm hc (triadicCorner 0 k y) (3 ^ k))
            (fun j => measurable_const) i
          exact hm.sub measurable_const
        exact measurable_dotProduct_apply hv hv
      · exact (measurable_const.mul (measurable_maxTraceB hcm hc n k)).mul
          (measurable_jDefect hcm hc n k p q)
    · refine Measurable.div_const (Measurable.mul ?_ ?_) _
      · refine Measurable.coe_nnreal_real (measurable_finset_sup_nnreal _ fun e _ => ?_)
        exact Measurable.real_toNNReal ((hcm e).inv)
      · exact measurable_const.mul (measurable_jValue_cube hcm hc _ _ p q)
  · unfold fluxMajorant
    refine Measurable.add (Finset.measurable_sum _ fun k _ => ?_) ?_
    · refine Measurable.div_const (Measurable.add ?_ ?_) _
      · refine measurable_const.mul (measurable_const.mul (Finset.measurable_sum _ fun y _ => ?_))
        have hv : ∀ i, Measurable fun ω =>
            (q - coarseA (c ω) (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc ω e) *ᵥ p) i := by
          intro i
          simp only [Pi.sub_apply]
          have hm := measurable_mulVec_apply (v := fun _ => p)
            (measurable_coarseA_cube hcm hc (triadicCorner 0 k y) (3 ^ k))
            (fun j => measurable_const) i
          exact measurable_const.sub hm
        exact measurable_dotProduct_apply hv hv
      · exact (measurable_const.mul (measurable_maxTraceA hcm hc n k)).mul
          (measurable_jDefect hcm hc n k p q)
    · refine Measurable.div_const (Measurable.mul ?_ ?_) _
      · refine Measurable.coe_nnreal_real (measurable_finset_sup_nnreal _ fun e _ => ?_)
        exact Measurable.real_toNNReal (hcm e)
      · exact measurable_const.mul (measurable_jValue_cube hcm hc _ _ p q)

end LatticeHC

end
