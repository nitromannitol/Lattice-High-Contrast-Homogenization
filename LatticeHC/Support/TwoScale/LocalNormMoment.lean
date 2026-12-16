import LatticeHC.Support.Analysis.LocalCorrector
import LatticeHC.Support.AppendixA.CoarseDefs
import LatticeHC.Support.TwoScale.AvgMoment

/-!
# The sixth moment of the Poincaré constant

In the proof of `e:general-dirichlet` and `e:general-bracket`:
`E (‖m‖_{2d,B} ‖ν‖_{2d,B})⁶ ≤ C M^{12d}` on every lattice cube `B`, under
moments of order `12d` of the weights and of the inverse conductances.
-/

open LatticeProb MeasureTheory
open scoped ENNReal

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- Young for the sixth power of a product: `(x y)^6 ≤ x^{12} + y^{12}` in `ℝ≥0∞`. -/
private theorem mul_rpow_six_le_pow_twelve_add (x y : ℝ≥0∞) :
    (x * y) ^ (6 : ℝ) ≤ x ^ 12 + y ^ 12 := by
  have h := prod_le_sum_pow_card (Finset.univ : Finset (Fin 2)) Finset.univ_nonempty
    ![x ^ (6 : ℝ), y ^ (6 : ℝ)]
  have hsq : ∀ t : ℝ≥0∞, (t ^ (6 : ℝ)) ^ 2 = t ^ 12 := fun t => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_natCast t 12]
    norm_num
  simp only [Fin.prod_univ_two, Fin.sum_univ_two, Finset.card_univ, Fintype.card_fin,
    Matrix.cons_val, hsq] at h
  rwa [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]

/-- The twelfth power of the `2d`-local norm is at most `1 +` the average of the `12d`-th powers:
`‖f‖_{2d}^{12} ≤ ‖f‖_{12d}^{12} = (avg f^{12d})^{1/d} ≤ 1 + avg f^{12d}`. -/
private theorem localNorm_pow_twelve_le_one_add_avg (hd : 1 ≤ d) (B : Finset (Site d))
    (hB : B.card ≠ 0) (f : Site d → ℝ≥0∞) :
    localNorm (2 * d) B f ^ 12 ≤ 1 + avg B (fun x => f x ^ (12 * d : ℝ)) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  calc localNorm (2 * d) B f ^ 12 ≤ localNorm (12 * d) B f ^ 12 :=
        pow_le_pow_left' (localNorm_le_localNorm_of_le (by positivity) (by linarith) hB f) 12
    _ ≤ 1 + avg B (fun x => f x ^ (12 * d : ℝ)) :=
        localNorm_pow_le_one_add_avg 12 (by norm_num) (by push_cast; linarith) B f

/-- **The sixth moment of the Poincaré constant on the box** (the proof of `e:general-dirichlet` and
`e:general-bracket`): there is `C(d)` such that, for a law with
`E c^{±12d} ≤ M^{12d}` and `E m^{12d} ≤ M^{12d}` (`M ≥ 1`) and every cube `B = z + {0, …, ℓ}^d`,
`E (‖m‖_{2d,B} ‖ν‖_{2d,B})⁶ ≤ C M^{12d}`: `x⁶y⁶ ≤ (x¹² + y¹²)/2`, `‖·‖_{2d} ≤ ‖·‖_{12d}`, and
`‖f‖_{12d}^{12} = (avg f^{12d})^{1/d} ≤ 1 + avg f^{12d}`. -/
theorem exists_lintegral_localNorm_mul_rpow_six_le (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (c : Ω → Edge d → ℝ), (∀ e, Measurable fun ω => c ω e) →
      ∀ (m : Ω → Site d → ℝ), (∀ x, Measurable fun ω => m ω x) →
      ∀ M : ℝ, 1 ≤ M → MomentBound μ c M (12 * d) →
      (∀ x, ∫⁻ ω, ENNReal.ofReal (m ω x) ^ (12 * d : ℝ) ∂μ ≤ ENNReal.ofReal M ^ (12 * d : ℝ)) →
      ∀ (z : Site d) (ℓ : ℕ),
      ∫⁻ ω, (localNorm (2 * d) (latticeCube z ℓ) (fun x => ENNReal.ofReal (m ω x)) *
          localNorm (2 * d) (latticeCube z ℓ) (nuField (c ω))) ^ (6 : ℝ) ∂μ ≤
        ENNReal.ofReal (C * M ^ (12 * d)) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) ≤ d := by linarith
  have hK0 : 0 ≤ (2 * (d : ℝ)) ^ ((12 * d : ℝ) - 1) := by positivity
  refine ⟨3 + 2 * d * (2 * (d : ℝ)) ^ ((12 * d : ℝ) - 1), by positivity, ?_⟩
  intro Ω _ μ _ c hcm m hmm M hM hmom hmM z ℓ
  have hQ : (latticeCube z ℓ).card ≠ 0 := by
    rw [latticeCube, card_qbox]
    positivity
  have hM0 : 0 ≤ M := by linarith
  have hMq : 1 ≤ ENNReal.ofReal M ^ (12 * d : ℝ) :=
    ENNReal.one_le_rpow (ENNReal.one_le_ofReal.2 hM) (by linarith)
  set Mq : ℝ≥0∞ := ENNReal.ofReal M ^ (12 * d : ℝ) with hMqdef
  have hmeas_m : ∀ x, Measurable fun ω => ENNReal.ofReal (m ω x) ^ (12 * d : ℝ) := fun x =>
    (hmm x).ennreal_ofReal.pow_const _
  have hmeas_c : ∀ e, Measurable fun ω => ENNReal.ofReal (c ω e) ^ (-(12 * d : ℝ)) := fun e =>
    (hcm e).ennreal_ofReal.pow_const _
  have hterm : ∀ x : Site d, Measurable fun ω => ENNReal.ofReal ((2 * (d : ℝ)) ^
      ((12 * d : ℝ) - 1)) * ∑ j : Fin d, (ENNReal.ofReal (c ω (x, j)) ^ (-(12 * d : ℝ)) +
        ENNReal.ofReal (c ω (x - unit j, j)) ^ (-(12 * d : ℝ))) := fun x =>
    measurable_const.mul (Finset.measurable_sum _ fun j _ => (hmeas_c _).add (hmeas_c _))
  have hX : Measurable fun ω => 1 + avg (latticeCube z ℓ)
      (fun x => ENNReal.ofReal (m ω x) ^ (12 * d : ℝ)) :=
    measurable_const.add (measurable_avg _ _ hmeas_m)
  have hpt : ∀ ω, (localNorm (2 * d) (latticeCube z ℓ) (fun x => ENNReal.ofReal (m ω x)) *
      localNorm (2 * d) (latticeCube z ℓ) (nuField (c ω))) ^ (6 : ℝ) ≤
      (1 + avg (latticeCube z ℓ) (fun x => ENNReal.ofReal (m ω x) ^ (12 * d : ℝ))) +
      (1 + avg (latticeCube z ℓ) (fun x => ENNReal.ofReal ((2 * (d : ℝ)) ^ ((12 * d : ℝ) - 1)) *
        ∑ j : Fin d, (ENNReal.ofReal (c ω (x, j)) ^ (-(12 * d : ℝ)) +
          ENNReal.ofReal (c ω (x - unit j, j)) ^ (-(12 * d : ℝ))))) := fun ω => by
    refine (mul_rpow_six_le_pow_twelve_add _ _).trans (add_le_add
      (localNorm_pow_twelve_le_one_add_avg hd _ hQ _) ?_)
    refine (localNorm_pow_twelve_le_one_add_avg hd _ hQ _).trans (add_le_add_right ?_ _)
    exact avg_mono _ fun x => nuField_rpow_le (c ω) x (by linarith)
  have hI1 : ∫⁻ ω, (1 + avg (latticeCube z ℓ)
      (fun x => ENNReal.ofReal (m ω x) ^ (12 * d : ℝ))) ∂μ ≤ 1 + Mq :=
    lintegral_one_add_avg_le μ _ hQ _ hmeas_m fun x _ => hmM x
  have hI2 : ∫⁻ ω, (1 + avg (latticeCube z ℓ) (fun x => ENNReal.ofReal
      ((2 * (d : ℝ)) ^ ((12 * d : ℝ) - 1)) * ∑ j : Fin d,
        (ENNReal.ofReal (c ω (x, j)) ^ (-(12 * d : ℝ)) +
          ENNReal.ofReal (c ω (x - unit j, j)) ^ (-(12 * d : ℝ))))) ∂μ ≤
      1 + ENNReal.ofReal ((2 * (d : ℝ)) ^ ((12 * d : ℝ) - 1)) * ((d : ℝ≥0∞) * (Mq + Mq)) :=
    lintegral_one_add_avg_le μ _ hQ _ hterm fun x _ =>
      lintegral_nu_majorant_le μ c hcm (fun e => (hmom e).2) _ x
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left hX]
  refine (add_le_add hI1 hI2).trans ?_
  have hMq' : Mq = ENNReal.ofReal (M ^ (12 * d)) := by
    rw [hMqdef, ENNReal.ofReal_pow hM0, ← ENNReal.rpow_natCast]
    push_cast
    rfl
  have hC : ENNReal.ofReal ((3 + 2 * d * (2 * (d : ℝ)) ^ ((12 * d : ℝ) - 1)) * M ^ (12 * d)) =
      (3 + 2 * (d : ℝ≥0∞) * ENNReal.ofReal ((2 * (d : ℝ)) ^ ((12 * d : ℝ) - 1))) * Mq := by
    rw [hMq', ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity)
      (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
    simp
  rw [hC]
  calc 1 + Mq + (1 + ENNReal.ofReal ((2 * (d : ℝ)) ^ ((12 * d : ℝ) - 1)) *
        ((d : ℝ≥0∞) * (Mq + Mq)))
      ≤ Mq + Mq + (Mq + ENNReal.ofReal ((2 * (d : ℝ)) ^ ((12 * d : ℝ) - 1)) *
        ((d : ℝ≥0∞) * (Mq + Mq))) := by gcongr
    _ = _ := by ring

end LatticeHC

end
