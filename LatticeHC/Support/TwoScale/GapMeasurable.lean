import LatticeHC.Support.TwoScale.GapMean

/-!
# Measurability of the trial function and the gap majorant

The trial function is a measurable function of the environment when the Dirichlet optimizers are,
and the gap majorant of the trial pair with the Green flow of `(m − 1)F` is a measurable function
of the environment.
-/

open LatticeProb Matrix

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- The quadratic form of a coarse matrix minus a multiple of the identity is measurable. -/
theorem measurable_dotProduct_mulVec_sub_smul_one {Ω : Type*} [MeasurableSpace Ω]
    {A : Ω → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ i j, Measurable fun ω => A ω i j) (D : ℝ)
    (s : Fin d → ℝ) :
    Measurable fun ω => s ⬝ᵥ ((A ω - D • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ s) := by
  simp only [dotProduct, mulVec, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
  exact Finset.measurable_sum _ fun i _ => measurable_const.mul
    (Finset.measurable_sum _ fun j _ => ((hA i j).sub measurable_const).mul_const _)

/-- The trial function is a measurable function of the environment at every site, when the
Dirichlet optimizers are measurable on their tiles. -/
theorem measurable_trialFunction_apply {Ω : Type*} [MeasurableSpace Ω] (L r : ℕ)
    (ū : Site d → ℝ) (uD : Ω → (Fin d → ℕ) → Site d → ℝ)
    (hmeas : ∀ y x, x ∈ latticeCube (tileCorner r y) r → Measurable fun ω => uD ω y x)
    (x : Site d) : Measurable fun ω => trialFunction L r ū (uD ω) x := by
  unfold trialFunction
  refine measurable_const.add (Finset.measurable_sum _ fun y _ => ?_)
  by_cases hx : x ∈ latticeCube (tileCorner r y) r
  · simp only [hx, if_true]
    exact (hmeas y x hx).sub_const _
  · simp only [hx, if_false]
    exact measurable_const

/-- **The gap majorant is measurable in the environment**: for measurable positive conductances
and measurable weights, the gap majorant of the trial pair with the Green flow of `(m − 1)F` is a
measurable function of `ω` (`measurable_coarseA_cube`, `measurable_coarseB_cube`, and the Green flow
is linear in `m`). -/
theorem measurable_gapMajorant {Ω : Type*} [MeasurableSpace Ω] (c : Ω → Edge d → ℝ)
    (hc : ∀ ω e, 0 < c ω e) (hcm : ∀ e, Measurable fun ω => c ω e) (m : Ω → Site d → ℝ)
    (hmm : ∀ x, Measurable fun ω => m ω x) (D : ℝ) (L r : ℕ) (ū F : Site d → ℝ) :
    Measurable fun ω =>
      gapMajorant (c ω) (hc ω) D L r ū (greenFlow L (fun x => (m ω x - 1) * F x)) := by
  unfold gapMajorant
  have hT₁ : Measurable fun ω => ((L : ℝ) ^ 2 * ∑ y ∈ tileIndex d L r,
      ∑ e ∈ edgesOf (tileCorner r y) r, faceWeight (tileCorner r y) r e * (c ω e - D) ^ 2 *
        ((ū e.tgt - ū e.src) - tileSlope ū r y e.2) ^ 2 / c ω e) :=
    measurable_const.mul (Finset.measurable_sum _ fun y _ => Finset.measurable_sum _ fun e _ =>
      ((measurable_const.mul (((hcm e).sub_const D).pow_const 2)).mul measurable_const).div
        (hcm e))
  have hT₂ : Measurable fun ω => (L : ℝ) ^ 2 * (r : ℝ) ^ d * ∑ y ∈ tileIndex d L r,
      (tileSlope ū r y ⬝ᵥ ((coarseA (c ω) (tileCorner r y) r (fun e _ => hc ω e) -
          D • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ tileSlope ū r y) +
        D ^ 2 * (tileSlope ū r y ⬝ᵥ ((coarseB (c ω) (tileCorner r y) r (fun e _ => hc ω e) -
          D⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ tileSlope ū r y))) :=
    measurable_const.mul (Finset.measurable_sum _ fun y _ =>
      (measurable_dotProduct_mulVec_sub_smul_one
        (fun i j => measurable_coarseA_cube hcm hc _ _ i j) D _).add
      (measurable_const.mul (measurable_dotProduct_mulVec_sub_smul_one
        (fun i j => measurable_coarseB_cube hcm hc _ _ i j) D⁻¹ _)))
  have hT₃ : Measurable fun ω => (L : ℝ) ^ 2 * ∑ e ∈ edgesOf (0 : Site d) L,
      (faceWeight 0 L e - ∑ y ∈ tileIndex d L r,
        (if e ∈ edgesOf (tileCorner r y) r then faceWeight (tileCorner r y) r e else 0)) *
        (c ω e - D) ^ 2 * (ū e.tgt - ū e.src) ^ 2 / c ω e :=
    measurable_const.mul (Finset.measurable_sum _ fun e _ =>
      ((measurable_const.mul (((hcm e).sub_const D).pow_const 2)).mul measurable_const).div
        (hcm e))
  have hT₄ : Measurable fun ω => ∑ e ∈ edgesOf (0 : Site d) L,
      greenFlow L (fun x => (m ω x - 1) * F x) e ^ 2 / (faceWeight 0 L e * c ω e) :=
    Finset.measurable_sum _ fun e he =>
      ((measurable_greenFlow_apply hmm L F he).pow_const 2).div
      (measurable_const.mul (hcm e))
  exact measurable_const.mul (((hT₁.add hT₂).add hT₃).add hT₄)

end LatticeHC

end
