import LatticeHC.Model.CoarseMoments
import LatticeHC.Support.AppendixA.BlockAverageVariance
import LatticeHC.Support.AppendixA.CoarseEntryIntegrable
import LatticeHC.Support.AppendixA.OptimizerPair

/-!
# The mean of J on a triadic cube

For a stationary law with moment bound and scalar means `E A_{□_k} = a_k Id`, `E B_{□_k} = b_k Id`,
the value `J(z + □_k, p, q)` is integrable with mean `(a_k |p|² + b_k |q|²)/2 − p·q`, since each
entry of the coarse matrices on `z + □_k` has the law of the entry on `□_k`.
-/

open LatticeProb Matrix MeasureTheory

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- The quadratic form of a matrix as a double sum over its entries. -/
theorem dotProduct_mulVec_eq_sum_sum (A : Matrix (Fin d) (Fin d) ℝ) (p : Fin d → ℝ) :
    p ⬝ᵥ (A *ᵥ p) = ∑ i, ∑ j, p i * (A i j * p j) := by
  simp only [dotProduct, mulVec, Finset.mul_sum]

/-- The mean of an entry of the coarse matrices on the translated cube `z + □_k` equals
that on `□_k`, namely `a_k δ_ij` and `b_k δ_ij`. -/
theorem integral_coarse_entry_triadic_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Ω → Edge d → ℝ} (hc : ∀ ω e, 0 < c ω e) (hcm : ∀ e, Measurable fun ω => c ω e)
    (hst : IsEdgeShiftStationary (μ.map c)) {a b : ℕ → ℝ}
    (hab : ∀ n i j, ∫ ω, triadicA c hc n ω i j ∂μ = a n * (1 : Matrix (Fin d) (Fin d) ℝ) i j ∧
      ∫ ω, triadicB c hc n ω i j ∂μ = b n * (1 : Matrix (Fin d) (Fin d) ℝ) i j)
    (z : Site d) (k : ℕ) (i j : Fin d) :
    (∫ ω, coarseA (c ω) z (3 ^ k) (fun e _ => hc ω e) i j ∂μ =
        a k * (1 : Matrix (Fin d) (Fin d) ℝ) i j) ∧
      ∫ ω, coarseB (c ω) z (3 ^ k) (fun e _ => hc ω e) i j ∂μ =
        b k * (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
  have hA := (integral_memLp_coarsePair_shift hc hcm hst z (3 ^ k)
    (ψ := fun P => P.1 i j) (by fun_prop)).1
  have hB := (integral_memLp_coarsePair_shift hc hcm hst z (3 ^ k)
    (ψ := fun P => P.2 i j) (by fun_prop)).1
  exact ⟨hA.trans (hab k i j).1, hB.trans (hab k i j).2⟩

/-- **The mean of `J` on a translated triadic cube**: for a stationary law with moment bound and
scalar means `E A_{□_k} = a_k Id`, `E B_{□_k} = b_k Id`, the value `J(z + □_k, p, q)` is integrable
with mean `(a_k |p|² + b_k |q|²)/2 − p·q` (each entry of the coarse matrices on `z + □_k` has the
law of the entry on `□_k`). -/
theorem integrable_jValue_and_integral_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M : ℝ} {c : Ω → Edge d → ℝ} (hc : ∀ ω e, 0 < c ω e)
    (hcm : ∀ e, Measurable fun ω => c ω e) (hst : IsEdgeShiftStationary (μ.map c))
    (hmom : MomentBound μ c M 1) {a b : ℕ → ℝ}
    (hab : ∀ n i j, ∫ ω, triadicA c hc n ω i j ∂μ = a n * (1 : Matrix (Fin d) (Fin d) ℝ) i j ∧
      ∫ ω, triadicB c hc n ω i j ∂μ = b n * (1 : Matrix (Fin d) (Fin d) ℝ) i j)
    (z : Site d) (k : ℕ) (p q : Fin d → ℝ) :
    Integrable (fun ω => jValue (c ω) z (3 ^ k) (fun e _ => hc ω e) p q) μ ∧
      ∫ ω, jValue (c ω) z (3 ^ k) (fun e _ => hc ω e) p q ∂μ =
        (a k * (p ⬝ᵥ p) + b k * (q ⬝ᵥ q)) / 2 - p ⬝ᵥ q := by
  have hint := fun i j => integrable_coarse_entry (L := 3 ^ k) hc hcm hmom z i j
  have hjv : (fun ω => jValue (c ω) z (3 ^ k) (fun e _ => hc ω e) p q) = fun ω =>
      ((∑ i, ∑ j, p i * (coarseA (c ω) z (3 ^ k) (fun e _ => hc ω e) i j * p j)) +
        (∑ i, ∑ j, q i * (coarseB (c ω) z (3 ^ k) (fun e _ => hc ω e) i j * q j))) / 2 -
          p ⬝ᵥ q := by
    funext ω
    rw [jValue, dotProduct_mulVec_eq_sum_sum, dotProduct_mulVec_eq_sum_sum]
  have hIA : ∀ i j, Integrable (fun ω =>
      p i * (coarseA (c ω) z (3 ^ k) (fun e _ => hc ω e) i j * p j)) μ :=
    fun i j => ((hint i j).1.mul_const (p j)).const_mul (p i)
  have hIB : ∀ i j, Integrable (fun ω =>
      q i * (coarseB (c ω) z (3 ^ k) (fun e _ => hc ω e) i j * q j)) μ :=
    fun i j => ((hint i j).2.mul_const (q j)).const_mul (q i)
  have hSA : Integrable (fun ω =>
      ∑ i, ∑ j, p i * (coarseA (c ω) z (3 ^ k) (fun e _ => hc ω e) i j * p j)) μ :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hIA i j
  have hSB : Integrable (fun ω =>
      ∑ i, ∑ j, q i * (coarseB (c ω) z (3 ^ k) (fun e _ => hc ω e) i j * q j)) μ :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hIB i j
  have hmean := integral_coarse_entry_triadic_eq hc hcm hst hab z k
  rw [hjv]
  have hS : Integrable (fun ω =>
      (∑ i, ∑ j, p i * (coarseA (c ω) z (3 ^ k) (fun e _ => hc ω e) i j * p j)) +
        ∑ i, ∑ j, q i * (coarseB (c ω) z (3 ^ k) (fun e _ => hc ω e) i j * q j)) μ :=
    hSA.add hSB
  refine ⟨(hS.div_const 2).sub (integrable_const _), ?_⟩
  have hEA : ∫ ω, ∑ i, ∑ j, p i * (coarseA (c ω) z (3 ^ k) (fun e _ => hc ω e) i j * p j) ∂μ =
      a k * (p ⬝ᵥ p) := by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hIA i j]
    simp only [integral_finsetSum _ fun j _ => hIA _ j, integral_const_mul, integral_mul_const,
      (hmean _ _).1, Matrix.one_apply, dotProduct]
    simp [mul_ite, ite_mul, Finset.mul_sum, mul_left_comm]
  have hEB : ∫ ω, ∑ i, ∑ j, q i * (coarseB (c ω) z (3 ^ k) (fun e _ => hc ω e) i j * q j) ∂μ =
      b k * (q ⬝ᵥ q) := by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hIB i j]
    simp only [integral_finsetSum _ fun j _ => hIB _ j, integral_const_mul, integral_mul_const,
      (hmean _ _).2, Matrix.one_apply, dotProduct]
    simp [mul_ite, ite_mul, Finset.mul_sum, mul_left_comm]
  rw [integral_sub (hS.div_const 2) (integrable_const _), integral_div,
    integral_add hSA hSB, hEA, hEB, integral_const]
  simp

end LatticeHC

end
