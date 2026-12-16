import LatticeHC.Support.TwoScale.GreenGradSum

/-!
# Products of Green-kernel gradients over an arbitrary finite set of edges

The estimate `Σ_{e ⊂ {0,…,L}^d} |∇G(· − x)(e)| |∇G(· − y)(e)| ≤ C (1 + |x − y|)^{2−d}` of
`exists_sum_edgesOf_greenGrad_mul_le` does not use the box: it only uses that each site is the
source of at most `d` edges. Here the sum runs over an arbitrary finite set `T` of edges, with the
same constant, which is what a flow built on all of `ℤ^d` (rather than inside a box) needs.
* Each edge is bounded by `C₁² K e.1` with `K z = (1 + |z − x|)^{1−d} (1 + |z − y|)^{1−d}`.
* `T` embeds into `(T.image Prod.fst) ×ˢ univ`, since `Edge d = Site d × Fin d`, which has `d`
  edges above each site; the sum of `K` over the finite set of sources is at most `∑' K`.
* The sum `∑' K` is bounded by the kernel convolution estimate.
-/

namespace LatticeHC

open LatticeProb

variable {d : ℕ}

noncomputable section

/-- **Products of Green-kernel gradients summed over any finite set of edges**: for `d ≥ 3` there
is `C` with `Σ_{e ∈ T} |∇G(· − x)(e)| |∇G(· − y)(e)| ≤ C (1 + |x − y|)^{2−d}` for every finite set
`T` of edges and all `x, y`, `G = srwGreenInf d`. This is `exists_sum_edgesOf_greenGrad_mul_le`
with the box replaced by an arbitrary `T`, since each site is the source of at most `d` edges. -/
theorem exists_sum_greenGrad_mul_le (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : Finset (Edge d)) (x y : Site d),
      ∑ e ∈ T,
          |srwGreenInf d (e.tgt - x) - srwGreenInf d (e.src - x)| *
            |srwGreenInf d (e.tgt - y) - srwGreenInf d (e.src - y)| ≤
        C * (1 + euclidNorm (x - y)) ^ (2 - (d : ℝ)) := by
  classical
  obtain ⟨C₁, hC₁, hgrad⟩ := exists_srwGreenInf_gradient d hd
  obtain ⟨C₂, hC₂, hconv⟩ := exists_tsum_rpow_mul_rpow_le (d := d) hd
  refine ⟨d * (C₁ ^ 2 * C₂), by positivity, fun T x y => ?_⟩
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
  calc ∑ e ∈ T,
        |srwGreenInf d (e.tgt - x) - srwGreenInf d (e.src - x)| *
          |srwGreenInf d (e.tgt - y) - srwGreenInf d (e.src - y)|
      ≤ ∑ e ∈ T, C₁ ^ 2 * K e.1 := Finset.sum_le_sum fun e _ => hedge e
    _ ≤ ∑ e ∈ T.image Prod.fst ×ˢ (Finset.univ : Finset (Fin d)), C₁ ^ 2 * K e.1 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun e _ _ => mul_nonneg (sq_nonneg _)
          (hKnn _)
        intro e he
        exact Finset.mem_product.2 ⟨Finset.mem_image_of_mem Prod.fst he, Finset.mem_univ _⟩
    _ = d * (C₁ ^ 2 * ∑ z ∈ T.image Prod.fst, K z) := by
        rw [Finset.sum_product]
        simp [Finset.sum_const, ← Finset.mul_sum]
    _ ≤ d * (C₁ ^ 2 * ∑' z, K z) := by
        gcongr
        exact Summable.sum_le_tsum _ (fun z _ => hKnn z) hsum
    _ ≤ d * (C₁ ^ 2 * (C₂ * (1 + euclidNorm (x - y)) ^ (2 - (d : ℝ)))) := by gcongr
    _ = d * (C₁ ^ 2 * C₂) * (1 + euclidNorm (x - y)) ^ (2 - (d : ℝ)) := by ring

end

end LatticeHC
