import LatticeHC.Model.Conductance

/-!
# Averages, local norms and the field `ν` in `ℝ≥0∞`: elementary moment bounds

Elementary inequalities and measure-theoretic lemmas for the averages `avg B f`, the local norms
`‖f‖_{q,B}` and the field `ν_x = Σ_{y ∼ x} c_{xy}⁻¹` of a field of conductances, as used for
moments of order `2d` (`e:local-corrector`): a power `t^s` with `0 ≤ s ≤ 1`, and a square `t²`,
are at most `1 +` a power of larger exponent; the `n`-th power of a local norm is at most
`1 +` the average of `q`-th powers; crude and four-factor AM–GM; the power mean bound for `ν`;
monotonicity and measurability of averages and of `ω ↦ ν_x^p`; and bounds of the expectation of an
average, of `1 +` an average and of `K Σ_{y ∼ x} c_{xy}^{-q}` by the expectations of the terms. No
moment hypothesis on the conductances is used beyond the stated bounds `E c_e^{±q} ≤ A`.
-/

open LatticeProb MeasureTheory
open scoped ENNReal NNReal

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- A power `t ^ s` with `0 ≤ s ≤ 1` is at most `1 + t` in `ℝ≥0∞`. -/
theorem rpow_le_one_add_self {t : ℝ≥0∞} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    t ^ s ≤ 1 + t := by
  rcases le_total t 1 with h | h
  · exact (ENNReal.rpow_le_one h hs0).trans le_self_add
  · calc t ^ s ≤ t ^ (1 : ℝ) := ENNReal.rpow_le_rpow_of_exponent_le h hs1
      _ = t := ENNReal.rpow_one t
      _ ≤ 1 + t := le_add_self

/-- **Crude AM–GM in `ℝ≥0∞`**: the product of the values of `f` on a nonempty finite set `s` is at
most the sum of their `|s|`-th powers (bound every factor by the largest one). -/
theorem prod_le_sum_pow_card {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ≥0∞) :
    ∏ i ∈ s, f i ≤ ∑ i ∈ s, f i ^ s.card := by
  obtain ⟨j, hj, hmax⟩ := s.exists_max_image f hs
  calc ∏ i ∈ s, f i ≤ ∏ _i ∈ s, f j := Finset.prod_le_prod (fun i _ => zero_le) hmax
    _ = f j ^ s.card := Finset.prod_const _
    _ ≤ ∑ i ∈ s, f i ^ s.card :=
        Finset.single_le_sum (f := fun i => f i ^ s.card) (fun i _ => zero_le) hj

/-- **AM–GM for four factors in `ℝ≥0∞`**: `(x y z w)^{1/2} ≤ x² + y² + z² + w²`. -/
theorem rpow_half_mul_le_add_sq (x y z w : ℝ≥0∞) :
    (x * y * z * w) ^ (1 / 2 : ℝ) ≤ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 := by
  have h := prod_le_sum_pow_card (Finset.univ : Finset (Fin 4)) Finset.univ_nonempty
    ![x ^ (1 / 2 : ℝ), y ^ (1 / 2 : ℝ), z ^ (1 / 2 : ℝ), w ^ (1 / 2 : ℝ)]
  have hsq : ∀ t : ℝ≥0∞, (t ^ (1 / 2 : ℝ)) ^ 4 = t ^ 2 := fun t => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_natCast t 2]
    norm_num
  simp only [Fin.prod_univ_four, Fin.sum_univ_four, Finset.card_univ, Fintype.card_fin,
    Matrix.cons_val, hsq] at h
  rwa [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]

/-- The expectation of an average over a nonempty finite set of measurable functions is at most the
common bound of their expectations. -/
theorem lintegral_avg_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (B : Finset (Site d))
    (hB : B.card ≠ 0) (f : Site d → Ω → ℝ≥0∞) (hf : ∀ x, Measurable (f x)) {A : ℝ≥0∞}
    (hA : ∀ x ∈ B, ∫⁻ ω, f x ω ∂μ ≤ A) :
    ∫⁻ ω, avg B (fun x => f x ω) ∂μ ≤ A := by
  simp only [avg]
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 (by exact_mod_cast hB)),
    lintegral_finsetSum _ fun x _ => hf x]
  calc _ ≤ (B.card : ℝ≥0∞)⁻¹ * ∑ _x ∈ B, A := mul_le_mul_right (Finset.sum_le_sum hA) _
    _ = A := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ENNReal.inv_mul_cancel
          (by exact_mod_cast hB) (ENNReal.natCast_ne_top _), one_mul]

/-- A square `t²` is at most `1 + t^q` in `ℝ≥0∞` for every real exponent `q ≥ 2`. -/
theorem sq_le_one_add_rpow {t : ℝ≥0∞} {q : ℝ} (hq : 2 ≤ q) : t ^ 2 ≤ 1 + t ^ q := by
  rcases le_total t 1 with h | h
  · exact (pow_le_one' h 2).trans le_self_add
  · calc t ^ 2 = t ^ (2 : ℝ) := (ENNReal.rpow_two t).symm
      _ ≤ t ^ q := ENNReal.rpow_le_rpow_of_exponent_le h hq
      _ ≤ 1 + t ^ q := le_add_self

/-- The `n`-th power of a local norm of exponent `q ≥ n ≥ 1` is at most `1 +` the average of the
`q`-th powers: `‖f‖_{q,B}^n ≤ 1 + avg_B f^q`. -/
theorem localNorm_pow_le_one_add_avg {q : ℝ} (n : ℕ) (hn0 : 0 < n) (hn : (n : ℝ) ≤ q)
    (B : Finset (Site d)) (f : Site d → ℝ≥0∞) :
    localNorm q B f ^ n ≤ 1 + avg B (fun x => f x ^ q) := by
  have hq0 : 0 < q := lt_of_lt_of_le (Nat.cast_pos.2 hn0) hn
  unfold localNorm
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  refine rpow_le_one_add_self (by positivity) ?_
  rw [div_mul_eq_mul_div, one_mul, div_le_one hq0]
  exact hn

/-- **Power mean for `ν`**: for `p ≥ 1`,
`ν_x^p ≤ (2d)^{p-1} Σ_{y ∼ x} (c_{xy}⁻¹)^p`, in `ℝ≥0∞`. -/
theorem nuField_rpow_le (c : Edge d → ℝ) (x : Site d) {p : ℝ} (hp : 1 ≤ p) :
    nuField c x ^ p ≤ ENNReal.ofReal ((2 * (d : ℝ)) ^ (p - 1)) * ∑ j : Fin d,
      ((ENNReal.ofReal (c (x, j))) ^ (-p) + (ENNReal.ofReal (c (x - unit j, j))) ^ (-p)) := by
  have h1 := ENNReal.rpow_sum_le_const_mul_sum_rpow (Finset.univ : Finset (Fin d))
    (fun j => (ENNReal.ofReal (c (x, j)))⁻¹ + (ENNReal.ofReal (c (x - unit j, j)))⁻¹) hp
  have h2 : ∀ j : Fin d, ((ENNReal.ofReal (c (x, j)))⁻¹ +
      (ENNReal.ofReal (c (x - unit j, j)))⁻¹) ^ p ≤ 2 ^ (p - 1) *
      ((ENNReal.ofReal (c (x, j))) ^ (-p) + (ENNReal.ofReal (c (x - unit j, j))) ^ (-p)) :=
    fun j => by
      refine (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp).trans (le_of_eq ?_)
      rw [ENNReal.inv_rpow, ENNReal.inv_rpow, ENNReal.rpow_neg, ENNReal.rpow_neg]
  have hp1 : 0 ≤ p - 1 := by linarith
  have h3 : ENNReal.ofReal ((2 * (d : ℝ)) ^ (p - 1)) =
      (d : ℝ≥0∞) ^ (p - 1) * 2 ^ (p - 1) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hp1, ENNReal.ofReal_mul (by norm_num),
      ENNReal.mul_rpow_of_nonneg _ _ hp1, mul_comm]
    simp
  rw [h3, mul_assoc, Finset.mul_sum]
  unfold nuField
  refine h1.trans ?_
  simp only [Finset.card_univ, Fintype.card_fin]
  refine mul_le_mul_right ?_ _
  exact Finset.sum_le_sum fun j _ => h2 j

/-- The average is monotone in the function. -/
theorem avg_mono (B : Finset (Site d)) {f g : Site d → ℝ≥0∞} (h : ∀ x, f x ≤ g x) :
    avg B f ≤ avg B g :=
  mul_le_mul_right (Finset.sum_le_sum fun x _ => h x) _

/-- An average of measurable functions is measurable. -/
theorem measurable_avg {Ω : Type*} [MeasurableSpace Ω] (B : Finset (Site d))
    (f : Site d → Ω → ℝ≥0∞) (hf : ∀ x, Measurable (f x)) :
    Measurable fun ω => avg B (fun x => f x ω) :=
  measurable_const.mul (Finset.measurable_sum _ fun x _ => hf x)

/-- `ω ↦ ν_x^p` is measurable when the conductances are. -/
theorem measurable_nuField_rpow {Ω : Type*} [MeasurableSpace Ω] (c : Ω → Edge d → ℝ)
    (hcm : ∀ e, Measurable fun ω => c ω e) (x : Site d) (p : ℝ) :
    Measurable fun ω => nuField (c ω) x ^ p := by
  have : Measurable fun ω => nuField (c ω) x := by
    unfold nuField
    refine Finset.measurable_sum _ fun j _ => Measurable.add ?_ ?_
    · exact ((hcm (x, j)).ennreal_ofReal).inv
    · exact ((hcm (x - unit j, j)).ennreal_ofReal).inv
  exact this.pow_const _

/-- The tile average of the `2d`-th powers of `m` is measurable in the environment. -/
theorem measurable_tile_avg_ofReal_rpow {Ω : Type*} [MeasurableSpace Ω] (m : Ω → Site d → ℝ)
    (hmm : ∀ x, Measurable fun ω => m ω x) (z : Site d) (ℓ : ℕ) :
    Measurable fun ω => avg (latticeCube z ℓ)
      (fun x => ENNReal.ofReal (m ω x) ^ (2 * d : ℝ)) :=
  measurable_avg _ _ fun x => ((hmm x).ennreal_ofReal).pow_const _

/-- The tile average of the `2d`-th powers of `ν` is measurable in the environment. -/
theorem measurable_tile_avg_nuField_rpow {Ω : Type*} [MeasurableSpace Ω]
    (c : Ω → Edge d → ℝ) (hcm : ∀ e, Measurable fun ω => c ω e) (z : Site d) (ℓ : ℕ) :
    Measurable fun ω => avg (latticeCube z ℓ) (fun x => nuField (c ω) x ^ (2 * d : ℝ)) :=
  measurable_avg _ _ fun x => measurable_nuField_rpow c hcm x _

/-- If each of finitely many measurable functions `f x`, `x ∈ B ≠ ∅`, has expectation at most `A`
under a probability measure, then `1 +` their average has expectation at most `1 + A`. -/
theorem lintegral_one_add_avg_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (B : Finset (Site d)) (hB : B.card ≠ 0) (f : Site d → Ω → ℝ≥0∞)
    (hf : ∀ x, Measurable (f x)) {A : ℝ≥0∞} (hA : ∀ x ∈ B, ∫⁻ ω, f x ω ∂μ ≤ A) :
    ∫⁻ ω, (1 + avg B (fun x => f x ω)) ∂μ ≤ 1 + A := by
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  exact add_le_add_right (lintegral_avg_le μ B hB f hf hA) _

/-- If `E c_e^{-q} ≤ A` for every edge `e`, then `E[K Σ_{y ∼ x} c_{xy}^{-q}] ≤ 2 d K A` at any
site `x`, in `ℝ≥0∞`. -/
theorem lintegral_nu_majorant_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (c : Ω → Edge d → ℝ) (hcm : ∀ e, Measurable fun ω => c ω e) {q : ℝ} {A : ℝ≥0∞}
    (hA : ∀ e, ∫⁻ ω, ENNReal.ofReal (c ω e) ^ (-q) ∂μ ≤ A) (K : ℝ≥0∞) (x : Site d) :
    ∫⁻ ω, K * ∑ j : Fin d, (ENNReal.ofReal (c ω (x, j)) ^ (-q) +
      ENNReal.ofReal (c ω (x - unit j, j)) ^ (-q)) ∂μ ≤ K * ((d : ℝ≥0∞) * (A + A)) := by
  have hmeas : ∀ e, Measurable fun ω => ENNReal.ofReal (c ω e) ^ (-q) := fun e =>
    (hcm e).ennreal_ofReal.pow_const _
  have hterm : ∀ j : Fin d, Measurable fun ω => ENNReal.ofReal (c ω (x, j)) ^ (-q) +
      ENNReal.ofReal (c ω (x - unit j, j)) ^ (-q) := fun j => (hmeas _).add (hmeas _)
  rw [lintegral_const_mul _ (Finset.measurable_sum _ fun j _ => hterm j),
    lintegral_finsetSum _ fun j _ => hterm j]
  refine mul_le_mul_right ?_ _
  calc ∑ j : Fin d, ∫⁻ ω, (ENNReal.ofReal (c ω (x, j)) ^ (-q) +
        ENNReal.ofReal (c ω (x - unit j, j)) ^ (-q)) ∂μ
      ≤ ∑ _j : Fin d, (A + A) := Finset.sum_le_sum fun j _ => by
        rw [lintegral_add_left (hmeas _)]
        exact add_le_add (hA _) (hA _)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end LatticeHC

end
