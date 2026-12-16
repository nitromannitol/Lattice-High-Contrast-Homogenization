import LatticeHC.Support.Analysis.KernelConvolution
import LatticeHC.Support.TwoScale.GreenFlow
import LatticeProb.Walk.GRGrad
import LatticeProb.Walk.GreenPointwise

/-!
# Products of Green-kernel gradients over the edges

Step 3 of the proof of `e:general-dirichlet` and `e:general-bracket`: for `d ≥ 3`,
`Σ_{e ⊂ {0,…,L}^d} |∇G(· − x)(e)| |∇G(· − y)(e)| ≤ C (1 + |x − y|)^{2−d}` with
`G = srwGreenInf d`, by the gradient bound of the Green kernel and the kernel convolution
estimate.
-/

open LatticeProb

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- The gradient of the Green function along an edge `e = (z, j)`, centred at `x`, is at most
`C₁ (1 + |z − x|)^{1−d}` (`d ≥ 3`), given the neighbour gradient bound with graph norm. -/
theorem abs_srwGreenInf_sub_le_of_gradient (hd : 3 ≤ d) {C₁ : ℝ} (hC₁ : 0 < C₁)
    (hgrad : ∀ y z : Site d, z ∈ nbrFinset y →
      |srwGreenInf d y - srwGreenInf d z| ≤ C₁ * (1 + (graphNorm y : ℝ)) ^ (1 - (d : ℝ)))
    (x : Site d) (e : Edge d) :
    |srwGreenInf d (e.tgt - x) - srwGreenInf d (e.src - x)| ≤
      C₁ * (1 + euclidNorm (e.src - x)) ^ (1 - (d : ℝ)) := by
  have hnbr : e.tgt - x ∈ nbrFinset (e.src - x) := by
    rw [LatticeProb.Graph.Zd.mem_nbrFinset]
    refine ⟨e.2, Or.inl ?_⟩
    simp only [Edge.tgt, Edge.src]
    abel
  rw [abs_sub_comm]
  refine (hgrad _ _ hnbr).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ hC₁.le
  have hle : euclidNorm (e.src - x) ≤ (graphNorm (e.src - x) : ℝ) := euclidNorm_le_graphNorm _
  have hpos : 0 < 1 + euclidNorm (e.src - x) := by linarith [euclidNorm_nonneg (e.src - x)]
  have hexp : 1 - (d : ℝ) ≤ 0 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  exact Real.rpow_le_rpow_of_nonpos hpos (by linarith) hexp

/-- **Products of Green-kernel gradients summed over the edges** (Step 3 of the proof of
`e:general-dirichlet` and `e:general-bracket`): for `d ≥ 3` there is `C` with
`Σ_{e ⊂ {0,…,L}^d} |∇G(· − x)(e)| |∇G(· − y)(e)| ≤ C (1 + |x − y|)^{2−d}` for all `x, y, L`,
`G = srwGreenInf d` (the gradient bound `exists_srwGreenInf_gradient`, `|·|₂ ≤ |·|₁`, and the
kernel convolution `exists_tsum_rpow_mul_rpow_le`). -/
theorem exists_sum_edgesOf_greenGrad_mul_le (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℕ) (x y : Site d),
      ∑ e ∈ edgesOf (0 : Site d) L,
          |srwGreenInf d (e.tgt - x) - srwGreenInf d (e.src - x)| *
            |srwGreenInf d (e.tgt - y) - srwGreenInf d (e.src - y)| ≤
        C * (1 + euclidNorm (x - y)) ^ (2 - (d : ℝ)) := by
  obtain ⟨C₁, hC₁, hgrad⟩ := exists_srwGreenInf_gradient d hd
  obtain ⟨C₂, hC₂, hconv⟩ := exists_tsum_rpow_mul_rpow_le (d := d) hd
  refine ⟨d * (C₁ ^ 2 * C₂), by positivity, fun L x y => ?_⟩
  set K : Site d → ℝ := fun z => (1 + euclidNorm (z - x)) ^ (1 - (d : ℝ)) *
    (1 + euclidNorm (z - y)) ^ (1 - (d : ℝ)) with hK
  have hKnn : ∀ z, 0 ≤ K z := fun z =>
    mul_nonneg (Real.rpow_nonneg (by linarith [euclidNorm_nonneg (z - x)]) _)
      (Real.rpow_nonneg (by linarith [euclidNorm_nonneg (z - y)]) _)
  obtain ⟨hsum, htsum⟩ := hconv x y
  have hedge : ∀ e : Edge d,
      |srwGreenInf d (e.tgt - x) - srwGreenInf d (e.src - x)| *
        |srwGreenInf d (e.tgt - y) - srwGreenInf d (e.src - y)| ≤ C₁ ^ 2 * K e.1 := by
    intro e
    have ha := abs_srwGreenInf_sub_le_of_gradient hd hC₁ hgrad x e
    have hb := abs_srwGreenInf_sub_le_of_gradient hd hC₁ hgrad y e
    calc _ ≤ (C₁ * (1 + euclidNorm (e.src - x)) ^ (1 - (d : ℝ))) *
          (C₁ * (1 + euclidNorm (e.src - y)) ^ (1 - (d : ℝ))) :=
          mul_le_mul ha hb (abs_nonneg _) (mul_nonneg hC₁.le
            (Real.rpow_nonneg (by linarith [euclidNorm_nonneg (e.src - x)]) _))
      _ = C₁ ^ 2 * K e.1 := by simp only [hK, Edge.src]; ring
  calc ∑ e ∈ edgesOf (0 : Site d) L,
        |srwGreenInf d (e.tgt - x) - srwGreenInf d (e.src - x)| *
          |srwGreenInf d (e.tgt - y) - srwGreenInf d (e.src - y)|
      ≤ ∑ e ∈ edgesOf (0 : Site d) L, C₁ ^ 2 * K e.1 := Finset.sum_le_sum fun e _ => hedge e
    _ ≤ ∑ e ∈ latticeCube (0 : Site d) L ×ˢ (Finset.univ : Finset (Fin d)), C₁ ^ 2 * K e.1 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun e _ _ => mul_nonneg (sq_nonneg _)
          (hKnn _)
        intro e he
        exact (Finset.mem_filter.1 he).1
    _ = d * (C₁ ^ 2 * ∑ z ∈ latticeCube (0 : Site d) L, K z) := by
        rw [Finset.sum_product]
        simp [Finset.sum_const, ← Finset.mul_sum]
    _ ≤ d * (C₁ ^ 2 * ∑' z, K z) := by
        gcongr
        exact Summable.sum_le_tsum _ (fun z _ => hKnn z) hsum
    _ ≤ d * (C₁ ^ 2 * (C₂ * (1 + euclidNorm (x - y)) ^ (2 - (d : ℝ)))) := by gcongr
    _ = d * (C₁ ^ 2 * C₂) * (1 + euclidNorm (x - y)) ^ (2 - (d : ℝ)) := by ring

end LatticeHC

end
