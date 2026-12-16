import LatticeHC.Support.WeakNorm.MzCount

/-!
# The even-moment Marcinkiewicz–Zygmund inequality

For `m ≥ 1` there is `C_m` such that independent
centered real random variables `X_i` with `E X_i^{2m} ≤ K` satisfy `E(Σ_i X_i)^{2m} ≤ C_m |ι|^m K`.
Expand the power over maps `Fin (2m) → ι`; a term in which some index occurs once has mean zero by
independence; every term is at most `2mK` since `|Π_j x_j| ≤ Σ_j x_j^{2m}`; and the remaining maps
number at most `C|ι|^m`.
-/

open Finset MeasureTheory ProbabilityTheory

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- The expansion of the `n`-th power of a finite sum as a sum over all maps `Fin n → ι`. -/
theorem sum_pow_eq_sum_prod_comp {ι : Type} [Fintype ι] (x : ι → ℝ) (n : ℕ) :
    (∑ i, x i) ^ n = ∑ f : Fin n → ι, ∏ j, x (f j) := by
  rw [Finset.sum_pow', Fintype.piFinset_univ]

/-- A product of `n` real numbers is at most the sum of their `n`-th powers in absolute value,
when `n` is positive and even. -/
theorem abs_prod_le_sum_pow {n : ℕ} (hn : Even n) (hn0 : n ≠ 0) (x : Fin n → ℝ) :
    |∏ j, x j| ≤ ∑ j, x j ^ n := by
  have hS : 0 ≤ ∑ j, x j ^ n := Finset.sum_nonneg fun j _ => hn.pow_nonneg (x j)
  have hle : ∀ j ∈ (univ : Finset (Fin n)), |x j| ^ n ≤ ∑ k, x k ^ n := by
    intro j _
    rw [hn.pow_abs]
    exact Finset.single_le_sum (f := fun k => x k ^ n)
      (fun k _ => hn.pow_nonneg (x k)) (Finset.mem_univ j)
  have hprod := Finset.prod_le_prod (s := (univ : Finset (Fin n))) (f := fun j => |x j| ^ n)
    (g := fun _ => ∑ k, x k ^ n) (fun j _ => by positivity) hle
  rw [Finset.prod_pow, ← Finset.abs_prod, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] at hprod
  exact le_of_pow_le_pow_left₀ hn0 hS hprod

section Moments

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ι : Type} {n : ℕ}

/-- A product of `n` measurable coordinates, each with integrable `n`-th power, is integrable
when `n` is positive and even. -/
theorem integrable_prod_comp (hn : Even n) (hn0 : n ≠ 0) {Y : ι → Ω → ℝ}
    (hY : ∀ i, Measurable (Y i)) (hint : ∀ i, Integrable (fun ω => Y i ω ^ n) μ)
    (f : Fin n → ι) : Integrable (fun ω => ∏ j, Y (f j) ω) μ := by
  refine Integrable.mono' (g := fun ω => ∑ j, Y (f j) ω ^ n)
    (integrable_finsetSum _ fun j _ => hint (f j)) ?_ ?_
  · exact (Finset.measurable_prod _ fun j _ => hY (f j)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]
      exact abs_prod_le_sum_pow hn hn0 fun j => Y (f j) ω

/-- The mean of a product of `n` measurable coordinates with `n`-th moments at most `K` is at most
`n K`, when `n` is positive and even. -/
theorem integral_prod_comp_le (hn : Even n) (hn0 : n ≠ 0) {Y : ι → Ω → ℝ}
    (hY : ∀ i, Measurable (Y i)) (hint : ∀ i, Integrable (fun ω => Y i ω ^ n) μ) {K : ℝ}
    (hK : ∀ i, ∫ ω, Y i ω ^ n ∂μ ≤ K) (f : Fin n → ι) :
    ∫ ω, ∏ j, Y (f j) ω ∂μ ≤ n * K := by
  calc ∫ ω, ∏ j, Y (f j) ω ∂μ ≤ ∫ ω, ∑ j, Y (f j) ω ^ n ∂μ :=
        integral_mono (integrable_prod_comp hn hn0 hY hint f)
          (integrable_finsetSum _ fun j _ => hint (f j)) fun ω =>
          (le_abs_self _).trans (abs_prod_le_sum_pow hn hn0 fun j => Y (f j) ω)
    _ = ∑ j, ∫ ω, Y (f j) ω ^ n ∂μ := integral_finsetSum _ fun j _ => hint (f j)
    _ ≤ ∑ _j : Fin n, K := Finset.sum_le_sum fun j _ => hK (f j)
    _ = n * K := by simp

/-- If a coordinate `i` occurs exactly once among `f 0, …, f (n-1)`, the mean of the product
`Π_j X_{f j}` of independent centered variables vanishes: the factor `X_i` is independent of the
product of the others. -/
theorem integral_prod_comp_eq_zero_of_singleton_fiber [Fintype ι] [DecidableEq ι]
    [IsProbabilityMeasure μ] {X : ι → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ) (hcent : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (f : Fin n → ι) (i : ι) (hi : (univ.filter fun j => f j = i).card = 1) :
    ∫ ω, ∏ j, X (f j) ω ∂μ = 0 := by
  obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hi
  have hfj₀ : f j₀ = i := by
    have : j₀ ∈ univ.filter fun j => f j = i := by rw [hj₀]; exact Finset.mem_singleton_self _
    exact (Finset.mem_filter.mp this).2
  have hne : ∀ j ∈ univ.erase j₀, f j ∈ (univ.erase i : Finset ι) := by
    intro j hj
    rw [Finset.mem_erase] at hj ⊢
    refine ⟨fun hji => hj.1 ?_, Finset.mem_univ _⟩
    have : j ∈ univ.filter fun j => f j = i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji⟩
    rw [hj₀] at this
    exact Finset.mem_singleton.mp this
  have hind' := hind.indepFun_finset ({i} : Finset ι) (univ.erase i) (by simp) hX
  have hφ : Measurable fun g : ({i} : Finset ι) → ℝ => g ⟨i, Finset.mem_singleton_self i⟩ :=
    measurable_pi_apply _
  have hψ : Measurable fun g : ↥(univ.erase i : Finset ι) → ℝ =>
      ∏ j ∈ univ.erase j₀, if h : f j ∈ (univ.erase i : Finset ι) then g ⟨f j, h⟩ else 1 := by
    refine Finset.measurable_prod _ fun j _ => ?_
    by_cases h : f j ∈ (univ.erase i : Finset ι)
    · simp only [h, dite_true]
      exact measurable_pi_apply _
    · simp only [h, dite_false]
      exact measurable_const
  have hcomp := hind'.comp hφ hψ
  have heq : (fun ω => ∏ j, X (f j) ω) =
      (fun ω => X i ω) * fun ω => ∏ j ∈ univ.erase j₀, X (f j) ω := by
    funext ω
    rw [← Finset.mul_prod_erase univ (fun j => X (f j) ω) (Finset.mem_univ j₀), hfj₀]
    rfl
  have hcomp' : IndepFun (fun ω => X i ω) (fun ω => ∏ j ∈ univ.erase j₀, X (f j) ω) μ := by
    convert hcomp using 2
    · rfl
    · simp only [Function.comp_apply]
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [dif_pos (hne j hj)]
  rw [heq, hcomp'.integral_mul_eq_mul_integral (hX i).aestronglyMeasurable
    (Finset.measurable_prod _ fun j _ => hX (f j)).aestronglyMeasurable, hcent i, zero_mul]

end Moments

/-- **The even-moment Marcinkiewicz–Zygmund inequality**: for `m ≥ 1` there is `C_m` such that for
independent centered real random variables `X_i`, `i ∈ ι`, with `E X_i^{2m} ≤ K`,
`E(Σ_i X_i)^{2m} ≤ C_m |ι|^m K`. Expand the power as a sum over `f : Fin (2m) → ι`; a term in which
some index occurs exactly once has mean zero by independence and centering; every term is at most
`K` in absolute value because
`Π_j |x_j| ≤ (2m)^{−1} Σ_j |x_j|^{2m}`; and the remaining terms number at most `C |ι|^m`
(`exists_card_no_singleton_fiber_le`). -/
theorem exists_integral_sum_pow_le (m : ℕ) (hm : 1 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      {ι : Type} [Fintype ι] (X : ι → Ω → ℝ), (∀ i, Measurable (X i)) → iIndepFun X μ →
      (∀ i, ∫ ω, X i ω ∂μ = 0) → ∀ K : ℝ,
      (∀ i, Integrable (fun ω => X i ω ^ (2 * m)) μ ∧ ∫ ω, X i ω ^ (2 * m) ∂μ ≤ K) →
      ∫ ω, (∑ i, X i ω) ^ (2 * m) ∂μ ≤ C * (Fintype.card ι : ℝ) ^ m * K := by
  classical
  obtain ⟨C₀, hC₀⟩ := exists_card_no_singleton_fiber_le m
  refine ⟨(C₀ : ℝ) * ((2 * m : ℕ) : ℝ), by positivity, ?_⟩
  intro Ω _ μ _ ι _ X hX hind hcent K hK
  have hn : Even (2 * m) := even_two_mul m
  have hn0 : 2 * m ≠ 0 := by omega
  have hint : ∀ i, Integrable (fun ω => X i ω ^ (2 * m)) μ := fun i => (hK i).1
  by_cases hι : Nonempty ι
  swap
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    simp [zero_pow hn0, zero_pow (by omega : m ≠ 0)]
  · obtain ⟨i₀⟩ := hι
    have hK0 : 0 ≤ K := (integral_nonneg fun ω => hn.pow_nonneg _).trans (hK i₀).2
    calc ∫ ω, (∑ i, X i ω) ^ (2 * m) ∂μ
        = ∫ ω, ∑ f : Fin (2 * m) → ι, ∏ j, X (f j) ω ∂μ := by
          simp_rw [sum_pow_eq_sum_prod_comp]
      _ = ∑ f : Fin (2 * m) → ι, ∫ ω, ∏ j, X (f j) ω ∂μ :=
          integral_finsetSum _ fun f _ => integrable_prod_comp hn hn0 hX hint f
      _ = ∑ f ∈ (univ : Finset (Fin (2 * m) → ι)).filter
            (fun f => ∀ i : ι, (univ.filter fun j => f j = i).card ≠ 1),
            ∫ ω, ∏ j, X (f j) ω ∂μ := by
          symm
          refine Finset.sum_filter_of_ne fun f _ hf => ?_
          by_contra h
          simp only [not_forall, not_not] at h
          obtain ⟨i, hi⟩ := h
          exact hf (integral_prod_comp_eq_zero_of_singleton_fiber hX hind hcent f i hi)
      _ ≤ ∑ f ∈ (univ : Finset (Fin (2 * m) → ι)).filter
            (fun f => ∀ i : ι, (univ.filter fun j => f j = i).card ≠ 1),
            ((2 * m : ℕ) : ℝ) * K :=
          Finset.sum_le_sum fun f _ =>
            integral_prod_comp_le hn hn0 hX hint (fun i => (hK i).2) f
      _ = (((univ : Finset (Fin (2 * m) → ι)).filter
            (fun f => ∀ i : ι, (univ.filter fun j => f j = i).card ≠ 1)).card : ℝ) *
            (((2 * m : ℕ) : ℝ) * K) := by simp
      _ ≤ ((C₀ * Fintype.card ι ^ m : ℕ) : ℝ) * (((2 * m : ℕ) : ℝ) * K) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hC₀ ι) (by positivity)
      _ = (C₀ : ℝ) * ((2 * m : ℕ) : ℝ) * (Fintype.card ι : ℝ) ^ m * K := by
          push_cast
          ring

end LatticeHC

end
