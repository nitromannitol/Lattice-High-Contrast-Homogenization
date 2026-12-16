import LatticeHC.Support.WeakNorm.JDefect
import LatticeHC.Support.WeakNorm.MzChild
import LatticeHC.Support.WeakNorm.ScaleMajorant
import LatticeHC.Support.WeakNorm.TailMean
import LatticeHC.Support.WeakNorm.TraceSandwich

/-!
# The maximal term of the children bound

`E[max_Q tr X_Q · jDefect_k] ≤ C
3^{d(n−k)/(4(d+1))}` at every scale (Hölder, union bound, moments), and, for a law of range `R < 3^ℓ
≤ 3^k` with bounded scalar means, `≤ dB₀ E jDefect_k + C 3^{d(n−k)/(4(d+1))} 3^{−d(k−ℓ)/2}`: the
trace sandwich at scale `ℓ`, the concentration of the child averages in `L^{4(d+1)}`, the union
bound and Hölder against the second moment of `jDefect`.
-/

open LatticeProb Matrix Finset MeasureTheory
open scoped Matrix.Norms.L2Operator ENNReal NNReal

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- A finite supremum of nonnegative parts is controlled affinely: if `f y ≤ a + D g y` on `s`,
then `sup_s f⁺ ≤ a + D sup_s g⁺`. -/
theorem sup_toNNReal_le_add_mul {ι : Type*} (s : Finset ι) (f g : ι → ℝ) {a D : ℝ}
    (ha : 0 ≤ a) (hD : 0 ≤ D) (h : ∀ y ∈ s, f y ≤ a + D * g y) :
    ((s.sup fun y => (f y).toNNReal : ℝ≥0) : ℝ) ≤
      a + D * ((s.sup fun y => (g y).toNNReal : ℝ≥0) : ℝ) := by
  set T : ℝ≥0 := s.sup fun y => (g y).toNNReal with hT
  have hT0 : (0 : ℝ) ≤ T := NNReal.coe_nonneg _
  have hle : (s.sup fun y => (f y).toNNReal) ≤ (a + D * T).toNNReal := by
    refine Finset.sup_le fun y hy => Real.toNNReal_le_toNNReal ?_
    have hg : g y ≤ T := (Real.le_coe_toNNReal _).trans
      (NNReal.coe_le_coe.2 (Finset.le_sup (f := fun y => (g y).toNNReal) hy))
    have := mul_le_mul_of_nonneg_left hg hD
    linarith [h y hy]
  have h2 := NNReal.coe_le_coe.2 hle
  rwa [Real.coe_toNNReal _ (by positivity)] at h2

/-- **Hölder and the union bound for a maximal factor against a nonnegative factor**: if
`mt ≤ a + D sup_y h_y`, `E h_y^r ≤ K` for each of the `|s|` indices, `r ≥ 2`, and `E jD² ≤ Cj`, then
`E[mt · jD] ≤ a E jD + D (|s| K)^{1/r} √Cj`. -/
theorem lintegral_mul_le_of_le_add_mul_sup {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {mt jD : Ω → ℝ} (hjm : Measurable jD) (hj0 : ∀ ω, 0 ≤ jD ω)
    {ι : Type*} (s : Finset ι) {h : Ω → ι → ℝ} (hm : ∀ y, Measurable fun ω => h ω y)
    {a D : ℝ} (ha : 0 ≤ a) (hD : 0 ≤ D)
    (hmt : ∀ ω, mt ω ≤ a + D * ((s.sup fun y => (h ω y).toNNReal : ℝ≥0) : ℝ))
    {r : ℝ} (hr : 2 ≤ r) {K Cj : ℝ} (hK : 0 ≤ K) (hCj0 : 0 ≤ Cj)
    (hKy : ∀ y, ∫⁻ ω, ENNReal.ofReal (h ω y) ^ r ∂μ ≤ ENNReal.ofReal K)
    (hCj : ∫⁻ ω, ENNReal.ofReal (jD ω) ^ 2 ∂μ ≤ ENNReal.ofReal Cj) :
    ∫⁻ ω, ENNReal.ofReal (mt ω * jD ω) ∂μ ≤
      ENNReal.ofReal a * ∫⁻ ω, ENNReal.ofReal (jD ω) ∂μ +
        ENNReal.ofReal (D * ((s.card : ℝ) * K) ^ (1 / r) * Real.sqrt Cj) := by
  set T : Ω → ℝ := fun ω => ((s.sup fun y => (h ω y).toNNReal : ℝ≥0) : ℝ) with hT
  have hr0 : 0 < r := by linarith
  have hTm : Measurable T := Measurable.coe_nnreal_real (measurable_finset_sup_nnreal s fun y _ =>
    (hm y).real_toNNReal)
  have hT0 : ∀ ω, 0 ≤ T ω := fun ω => NNReal.coe_nonneg _
  have hpt : ∀ ω, ENNReal.ofReal (mt ω * jD ω) ≤
      ENNReal.ofReal a * ENNReal.ofReal (jD ω) + ENNReal.ofReal (D * T ω) * ENNReal.ofReal (jD ω) :=
    fun ω => by
    have h1 : mt ω * jD ω ≤ (a + D * T ω) * jD ω := mul_le_mul_of_nonneg_right (hmt ω) (hj0 ω)
    refine (ENNReal.ofReal_le_ofReal h1).trans (le_of_eq ?_)
    rw [add_mul, ENNReal.ofReal_add (mul_nonneg ha (hj0 ω)) (mul_nonneg (mul_nonneg hD (hT0 ω))
      (hj0 ω)), ENNReal.ofReal_mul ha, ENNReal.ofReal_mul (mul_nonneg hD (hT0 ω))]
  have hg : Measurable fun ω => ENNReal.ofReal (jD ω) := ENNReal.measurable_ofReal.comp hjm
  have hfm : Measurable fun ω => D * T ω := hTm.const_mul D
  calc ∫⁻ ω, ENNReal.ofReal (mt ω * jD ω) ∂μ
      ≤ ∫⁻ ω, (ENNReal.ofReal a * ENNReal.ofReal (jD ω) +
          ENNReal.ofReal (D * T ω) * ENNReal.ofReal (jD ω)) ∂μ := lintegral_mono hpt
    _ = ENNReal.ofReal a * ∫⁻ ω, ENNReal.ofReal (jD ω) ∂μ +
          ∫⁻ ω, ENNReal.ofReal (D * T ω) * ENNReal.ofReal (jD ω) ∂μ := by
        rw [lintegral_add_left (hg.const_mul _), lintegral_const_mul _ hg]
    _ ≤ _ := by
        gcongr
        have hH := lintegral_ofReal_mul_le_rpow_mul_rpow (μ := μ) hfm
          (fun ω => mul_nonneg hD (hT0 ω)) hg hr
        have hU := lintegral_ofReal_sup_toNNReal_rpow_le s (μ := μ) hm hr0 hKy
        have hE1 : ∫⁻ ω, ENNReal.ofReal (D * T ω) ^ r ∂μ =
            ENNReal.ofReal D ^ r * ∫⁻ ω, ENNReal.ofReal (T ω) ^ r ∂μ := by
          simp_rw [ENNReal.ofReal_mul hD, ENNReal.mul_rpow_of_nonneg _ _ hr0.le]
          exact lintegral_const_mul _ ((ENNReal.measurable_ofReal.comp hTm).pow_const r)
        have hE2 : ∫⁻ ω, ENNReal.ofReal (jD ω) ^ (2 : ℝ) ∂μ =
            ∫⁻ ω, ENNReal.ofReal (jD ω) ^ 2 ∂μ := by
          simp_rw [ENNReal.rpow_two]
        rw [hE1, hE2] at hH
        have h1 : (ENNReal.ofReal D ^ r * ∫⁻ ω, ENNReal.ofReal (T ω) ^ r ∂μ) ^ (1 / r) ≤
            ENNReal.ofReal D * ENNReal.ofReal (((s.card : ℝ) * K) ^ (1 / r)) := by
          calc (ENNReal.ofReal D ^ r * ∫⁻ ω, ENNReal.ofReal (T ω) ^ r ∂μ) ^ (1 / r)
              ≤ (ENNReal.ofReal D ^ r * ((s.card : ℝ≥0∞) * ENNReal.ofReal K)) ^ (1 / r) := by
                gcongr
            _ = ENNReal.ofReal D * ENNReal.ofReal (((s.card : ℝ) * K) ^ (1 / r)) := by
                rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
                  mul_one_div_cancel hr0.ne', ENNReal.rpow_one,
                  ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
                  ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
        have h2 : (∫⁻ ω, ENNReal.ofReal (jD ω) ^ 2 ∂μ) ^ (1 / (2 : ℝ)) ≤
            ENNReal.ofReal (Real.sqrt Cj) := by
          calc (∫⁻ ω, ENNReal.ofReal (jD ω) ^ 2 ∂μ) ^ (1 / (2 : ℝ))
              ≤ ENNReal.ofReal Cj ^ (1 / (2 : ℝ)) := by gcongr
            _ = ENNReal.ofReal (Real.sqrt Cj) := by
                rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg hCj0 (by norm_num)]
        refine hH.trans ?_
        calc _ ≤ (ENNReal.ofReal D * ENNReal.ofReal (((s.card : ℝ) * K) ^ (1 / r))) *
              ENNReal.ofReal (Real.sqrt Cj) := by gcongr
          _ = _ := by
            rw [← ENNReal.ofReal_mul hD, ← ENNReal.ofReal_mul (mul_nonneg hD (by positivity))]

/-- The trace of a matrix is at most `d` times its norm. -/
theorem trace_le_card_mul_norm (M : Matrix (Fin d) (Fin d) ℝ) : M.trace ≤ d * ‖M‖ := by
  have := trace_le_of_diag_le (M := M) (S := M) 0 (fun i => le_rfl)
  simpa using this

/-- The number of subcubes of scale `k` of `□_n` as a real power of `3`. -/
theorem card_triadicIndex_cast (j : ℕ) :
    ((triadicIndex d j).card : ℝ) = (3 : ℝ) ^ ((d : ℝ) * (j : ℝ)) := by
  have h : (d : ℝ) * (j : ℝ) = ((j * d : ℕ) : ℝ) := by push_cast; ring
  rw [card_triadicIndex_eq_pow, h, Real.rpow_natCast, pow_mul]
  push_cast
  rfl

/-- The crude constant: `(3^{d(n−k)} X^r)^{1/r} = 3^{d(n−k)/r} X`. -/
theorem card_mul_rpow_rpow_inv_eq (j : ℕ) {X r : ℝ} (hX : 0 ≤ X) (hr : 0 < r) :
    (((triadicIndex d j).card : ℝ) * X ^ r) ^ (1 / r) = (3 : ℝ) ^ ((d : ℝ) * (j : ℝ) / r) * X := by
  rw [card_triadicIndex_cast, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul
    (by norm_num), one_div, Real.rpow_rpow_inv hX hr.ne', div_eq_mul_inv]

/-- `max_Q tr B_Q ≤ d max_Q ‖B_Q‖`. -/
theorem maxTraceB_le_mul_sup_norm (c : Edge d → ℝ) (hc : ∀ e, 0 < c e) (n k : ℕ) :
    maxTraceB c hc n k ≤ 0 + d * (((triadicIndex d (n - k)).sup fun y =>
      (‖coarseB c (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc e)‖).toNNReal : ℝ≥0) : ℝ) :=
  sup_toNNReal_le_add_mul _ _ _ le_rfl (Nat.cast_nonneg d) fun y _ => by
    simpa using trace_le_card_mul_norm (coarseB c (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc e))

/-- `max_Q tr A_Q ≤ d max_Q ‖A_Q‖`. -/
theorem maxTraceA_le_mul_sup_norm (c : Edge d → ℝ) (hc : ∀ e, 0 < c e) (n k : ℕ) :
    maxTraceA c hc n k ≤ 0 + d * (((triadicIndex d (n - k)).sup fun y =>
      (‖coarseA c (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc e)‖).toNNReal : ℝ≥0) : ℝ) :=
  sup_toNNReal_le_add_mul _ _ _ le_rfl (Nat.cast_nonneg d) fun y _ => by
    simpa using trace_le_card_mul_norm (coarseA c (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc e))

/-- The pair of coarse matrices of the child of scale `ℓ` of `z + □` with index `y` is the pair of
the child of `□` with index `y` for the translated conductances. -/
theorem coarsePair_triadicCorner_eq_shift (c : Edge d → ℝ) (hc : ∀ e, 0 < c e) (z : Site d)
    (ℓ : ℕ) (y : Fin d → ℕ) :
    coarsePair c hc (triadicCorner z ℓ y) (3 ^ ℓ) =
      coarsePair (shiftEdgeField z c) (fun e => hc (z + e.1, e.2))
        (fun i => (3 ^ ℓ * y i : ℤ)) (3 ^ ℓ) :=
  Prod.ext (coarseA_triadicCorner_eq_shift c hc z ℓ y) (coarseB_triadicCorner_eq_shift c hc z ℓ y)

/-- The pair of coarse matrices of a cube is a function of the restriction of the conductances to
its edges. -/
theorem coarsePair_eq_coarseAR_coarseBR (c : Edge d → ℝ) (hc : ∀ e, 0 < c e) (z : Site d)
    (L : ℕ) :
    coarsePair c hc z L = ((coarseAR z L (fun e : edgesOf z L => c e.1) : Fin d → Fin d → ℝ),
      (coarseBR z L (fun e : edgesOf z L => c e.1) : Fin d → Fin d → ℝ)) :=
  Prod.ext (coarseA_eq_coarseAR c hc z L) (coarseB_eq_coarseBR c hc z L)

/-- The pair of coarse matrices of a cube, as a measurable function of the conductances. -/
theorem measurable_coarseAR_coarseBR_pair (z : Site d) (L : ℕ) :
    Measurable (fun ξ : Edge d → ℝ =>
      ((coarseAR z L (fun e : edgesOf z L => ξ e.1) : Fin d → Fin d → ℝ),
        (coarseBR z L (fun e : edgesOf z L => ξ e.1) : Fin d → Fin d → ℝ)) :
      (Edge d → ℝ) → (Fin d → Fin d → ℝ) × (Fin d → Fin d → ℝ)) := by
  have hr : Measurable fun ξ : Edge d → ℝ => (fun e : edgesOf z L => ξ e.1) :=
    measurable_pi_lambda _ fun e => measurable_pi_apply e.1
  refine Measurable.prodMk ?_ ?_
  · exact measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j =>
      (measurable_coarseAR z L i j).comp hr
  · exact measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j =>
      (measurable_coarseBR z L i j).comp hr

/-- **Transfer of a functional of the children of a translated cube** (stationarity): the law of
`G(Σ_{y∈Y} φ(X_{Q_y}))` for the children `Q_y` of scale `ℓ` of `z + □` is that for the children of
`□`. -/
theorem lintegral_comp_sum_coarsePair_triadicCorner {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {c : Ω → Edge d → ℝ} (hc : ∀ ω e, 0 < c ω e)
    (hcm : ∀ e, Measurable fun ω => c ω e) (hst : IsEdgeShiftStationary (μ.map c)) (z : Site d)
    (ℓ : ℕ) (Y : Finset (Fin d → ℕ))
    {φ : (Fin d → Fin d → ℝ) × (Fin d → Fin d → ℝ) → ℝ} (hφ : Measurable φ)
    {G : ℝ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω, G (∑ y ∈ Y, φ (coarsePair (c ω) (hc ω) (triadicCorner z ℓ y) (3 ^ ℓ))) ∂μ =
      ∫⁻ ω, G (∑ y ∈ Y, φ (coarsePair (c ω) (hc ω) (fun i => (3 ^ ℓ * y i : ℤ)) (3 ^ ℓ))) ∂μ := by
  set W : (Edge d → ℝ) → ℝ≥0∞ := fun ξ => G (∑ y ∈ Y, φ
    ((coarseAR (fun i => (3 ^ ℓ * y i : ℤ)) (3 ^ ℓ)
        (fun e : edgesOf (fun i => (3 ^ ℓ * y i : ℤ)) (3 ^ ℓ) => ξ e.1) : Fin d → Fin d → ℝ),
      (coarseBR (fun i => (3 ^ ℓ * y i : ℤ)) (3 ^ ℓ)
        (fun e : edgesOf (fun i => (3 ^ ℓ * y i : ℤ)) (3 ^ ℓ) => ξ e.1) : Fin d → Fin d → ℝ)))
    with hW
  have hWm : Measurable W :=
    hG.comp (Finset.measurable_sum _ fun y _ =>
      hφ.comp (measurable_coarseAR_coarseBR_pair (fun i => (3 ^ ℓ * y i : ℤ)) (3 ^ ℓ)))
  have key := lintegral_shift_eq_of_edgeShiftStationary hcm hst z hWm
  calc ∫⁻ ω, G (∑ y ∈ Y, φ (coarsePair (c ω) (hc ω) (triadicCorner z ℓ y) (3 ^ ℓ))) ∂μ
      = ∫⁻ ω, W (shiftEdgeField z (c ω)) ∂μ := by
        refine lintegral_congr fun ω => ?_
        simp only [hW]
        congr 1
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [coarsePair_triadicCorner_eq_shift, coarsePair_eq_coarseAR_coarseBR]
        rfl
    _ = ∫⁻ ω, W (c ω) ∂μ := key
    _ = _ := by
        refine lintegral_congr fun ω => ?_
        simp only [hW]
        congr 1
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [coarsePair_eq_coarseAR_coarseBR]
        rfl

/-- A high even power of the operator norm of a matrix is at most `d^{2n}` times the sum of the same
powers of its entries: `‖Z‖^{2(n+1)} ≤ d^n d^n Σ_{ij} Z_{ij}^{2(n+1)}`. -/
theorem norm_pow_le_sum_entries_pow (n : ℕ) (Z : Matrix (Fin d) (Fin d) ℝ) :
    ‖Z‖ ^ (2 * (n + 1)) ≤ (d : ℝ) ^ n * ((d : ℝ) ^ n * ∑ i, ∑ j, Z i j ^ (2 * (n + 1))) := by
  have h1 := opNorm_sq_le_sum_sq_entries Z
  have h2 : ‖Z‖ ^ (2 * (n + 1)) = (‖Z‖ ^ 2) ^ (n + 1) := by rw [← pow_mul]
  have h3 : ∀ i, (∑ j, Z i j ^ 2) ^ (n + 1) ≤ (d : ℝ) ^ n * ∑ j, Z i j ^ (2 * (n + 1)) := by
    intro i
    have := pow_sum_le_card_mul_sum_pow (s := (Finset.univ : Finset (Fin d)))
      (f := fun j => Z i j ^ 2) (fun j _ => sq_nonneg _) n
    simpa [← pow_mul] using this
  rw [h2]
  calc (‖Z‖ ^ 2) ^ (n + 1) ≤ (∑ i, ∑ j, Z i j ^ 2) ^ (n + 1) :=
        pow_le_pow_left₀ (by positivity) h1 _
    _ ≤ ((Finset.univ : Finset (Fin d)).card : ℝ) ^ n * ∑ i, (∑ j, Z i j ^ 2) ^ (n + 1) :=
        pow_sum_le_card_mul_sum_pow (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _) n
    _ ≤ (d : ℝ) ^ n * ∑ i, ((d : ℝ) ^ n * ∑ j, Z i j ^ (2 * (n + 1))) := by
        simp only [Finset.card_univ, Fintype.card_fin]
        gcongr with i
        exact h3 i
    _ = (d : ℝ) ^ n * ((d : ℝ) ^ n * ∑ i, ∑ j, Z i j ^ (2 * (n + 1))) := by
        rw [← Finset.mul_sum]

/-- A measurable real function whose `2m`-th power has finite integral is in `L^{2m}`. -/
theorem memLp_two_mul_of_lintegral_pow_lt_top {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : Measurable f) {m : ℕ} (hm : 1 ≤ m)
    (h : ∫⁻ ω, ENNReal.ofReal (f ω ^ (2 * m)) ∂μ < ⊤) : MemLp f (2 * m) μ := by
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by simp; omega)
    (ENNReal.mul_ne_top (by norm_num) (ENNReal.natCast_ne_top m))]
  have hp : (2 * (m : ℝ≥0∞)).toReal = ((2 * m : ℕ) : ℝ) := by simp
  rw [hp]
  refine lt_of_le_of_lt (le_of_eq ?_) h
  refine lintegral_congr fun ω => ?_
  rw [ENNReal.rpow_natCast, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
    (even_two_mul m).pow_abs]

/-- **Moment of a shifted entry of the coarse matrix**: if `E ‖X‖^{2m} ≤ Nm` and `|β| ≤ B₀`, the
`2m`-th moment of the entry `X_{ij} − β δ_{ij}` is at most `2^{2m−1}(Nm + B₀^{2m})`. -/
theorem lintegral_entry_sub_pow_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {c : Ω → Edge d → ℝ} (hc : ∀ ω e, 0 < c ω e)
    (hcm : ∀ e, Measurable fun ω => c ω e) {ℓ m : ℕ}
    {X : (Fin d → Fin d → ℝ) × (Fin d → Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    (hXm : ∀ i j, Measurable fun P => X P i j) {β B₀ Nm : ℝ} (hNm : 0 ≤ Nm) (hβ : |β| ≤ B₀)
    (hXn : ∫⁻ ω, ENNReal.ofReal ‖X (coarsePair (c ω) (hc ω) 0 (3 ^ ℓ))‖ ^ (2 * m) ∂μ ≤
      ENNReal.ofReal Nm) (i j : Fin d) :
    ∫⁻ ω, ENNReal.ofReal ((X (coarsePair (c ω) (hc ω) 0 (3 ^ ℓ)) i j -
        β * (1 : Matrix (Fin d) (Fin d) ℝ) i j) ^ (2 * m)) ∂μ ≤
      ENNReal.ofReal (2 ^ (2 * m - 1) * (Nm + B₀ ^ (2 * m))) := by
  have hB₀ : 0 ≤ B₀ := (abs_nonneg β).trans hβ
  have hP := measurable_coarsePair hcm hc 0 (3 ^ ℓ)
  have hnorm : Measurable fun ω => ‖X (coarsePair (c ω) (hc ω) 0 (3 ^ ℓ))‖ :=
    measurable_norm_of_measurable_entries fun i j => (hXm i j).comp hP
  have hone : |(1 : Matrix (Fin d) (Fin d) ℝ) i j| ≤ 1 := by
    simp only [Matrix.one_apply]
    split_ifs <;> simp
  have hpt : ∀ ω, ENNReal.ofReal ((X (coarsePair (c ω) (hc ω) 0 (3 ^ ℓ)) i j -
        β * (1 : Matrix (Fin d) (Fin d) ℝ) i j) ^ (2 * m)) ≤
      ENNReal.ofReal (2 ^ (2 * m - 1)) *
        (ENNReal.ofReal ‖X (coarsePair (c ω) (hc ω) 0 (3 ^ ℓ))‖ ^ (2 * m) +
          ENNReal.ofReal (B₀ ^ (2 * m))) := by
    intro ω
    set Y := X (coarsePair (c ω) (hc ω) 0 (3 ^ ℓ)) with hY
    have h1 : |Y i j - β * (1 : Matrix (Fin d) (Fin d) ℝ) i j| ≤ ‖Y‖ + B₀ := by
      refine (abs_sub _ _).trans (add_le_add (abs_entry_le_l2_opNorm _ i j) ?_)
      rw [abs_mul]
      nlinarith [abs_nonneg β, abs_nonneg ((1 : Matrix (Fin d) (Fin d) ℝ) i j)]
    have h2 : (Y i j - β * (1 : Matrix (Fin d) (Fin d) ℝ) i j) ^ (2 * m) ≤
        (‖Y‖ + B₀) ^ (2 * m) := by
      rw [← (even_two_mul m).pow_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 _
    have h3 := add_pow_le (norm_nonneg Y) hB₀ (2 * m)
    refine (ENNReal.ofReal_le_ofReal (h2.trans h3)).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_pow (norm_nonneg _)]
  calc ∫⁻ ω, ENNReal.ofReal ((X (coarsePair (c ω) (hc ω) 0 (3 ^ ℓ)) i j -
        β * (1 : Matrix (Fin d) (Fin d) ℝ) i j) ^ (2 * m)) ∂μ
      ≤ ∫⁻ ω, ENNReal.ofReal (2 ^ (2 * m - 1)) *
        (ENNReal.ofReal ‖X (coarsePair (c ω) (hc ω) 0 (3 ^ ℓ))‖ ^ (2 * m) +
          ENNReal.ofReal (B₀ ^ (2 * m))) ∂μ := lintegral_mono hpt
    _ = ENNReal.ofReal (2 ^ (2 * m - 1)) *
        (∫⁻ ω, ENNReal.ofReal ‖X (coarsePair (c ω) (hc ω) 0 (3 ^ ℓ))‖ ^ (2 * m) ∂μ +
          ENNReal.ofReal (B₀ ^ (2 * m))) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ ENNReal.ofReal (2 ^ (2 * m - 1)) * (ENNReal.ofReal Nm + ENNReal.ofReal (B₀ ^ (2 * m))) := by
        gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_add hNm (by positivity), ← ENNReal.ofReal_mul (by positivity)]

/-- **The shifted entry is in `L^{2m}` and centred**: under the hypotheses of
`lintegral_entry_sub_pow_le` and `E X_{ij} = β δ_{ij}`, the entry `X_{ij} − β δ_{ij}` of the
coarse matrix is in `L^{2m}` and has mean zero. -/
theorem memLp_integral_entry_sub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {c : Ω → Edge d → ℝ} (hc : ∀ ω e, 0 < c ω e)
    (hcm : ∀ e, Measurable fun ω => c ω e) {ℓ m : ℕ} (hm : 1 ≤ m)
    {X : (Fin d → Fin d → ℝ) × (Fin d → Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    (hXm : ∀ i j, Measurable fun P => X P i j) {β B₀ Nm : ℝ} (hNm : 0 ≤ Nm) (hβ : |β| ≤ B₀)
    (hXn : ∫⁻ ω, ENNReal.ofReal ‖X (coarsePair (c ω) (hc ω) 0 (3 ^ ℓ))‖ ^ (2 * m) ∂μ ≤
      ENNReal.ofReal Nm)
    (hmean : ∀ i j, ∫ ω, X (coarsePair (c ω) (hc ω) 0 (3 ^ ℓ)) i j ∂μ =
      β * (1 : Matrix (Fin d) (Fin d) ℝ) i j) (i j : Fin d) :
    MemLp (fun ω => X (coarsePair (c ω) (hc ω) 0 (3 ^ ℓ)) i j -
        β * (1 : Matrix (Fin d) (Fin d) ℝ) i j) (2 * m) μ ∧
      ∫ ω, (X (coarsePair (c ω) (hc ω) 0 (3 ^ ℓ)) i j -
        β * (1 : Matrix (Fin d) (Fin d) ℝ) i j) ∂μ = 0 := by
  have hP := measurable_coarsePair hcm hc 0 (3 ^ ℓ)
  have hφm : Measurable fun ω => X (coarsePair (c ω) (hc ω) 0 (3 ^ ℓ)) i j -
      β * (1 : Matrix (Fin d) (Fin d) ℝ) i j := ((hXm i j).comp hP).sub measurable_const
  have hmem : MemLp (fun ω => X (coarsePair (c ω) (hc ω) 0 (3 ^ ℓ)) i j -
      β * (1 : Matrix (Fin d) (Fin d) ℝ) i j) (2 * m) μ :=
    memLp_two_mul_of_lintegral_pow_lt_top hφm hm
      (lt_of_le_of_lt (lintegral_entry_sub_pow_le hc hcm hXm hNm hβ hXn i j)
        ENNReal.ofReal_lt_top)
  refine ⟨hmem, ?_⟩
  have h1 : (1 : ENNReal) ≤ 2 * m := by
    have : (1 : ℝ≥0∞) ≤ ((2 * m : ℕ) : ℝ≥0∞) := by exact_mod_cast (by omega : 1 ≤ 2 * m)
    simpa using this
  have hint := hmem.integrable h1
  have hint2 : Integrable (fun ω => X (coarsePair (c ω) (hc ω) 0 (3 ^ ℓ)) i j) μ := by
    refine ((hint.add (integrable_const (β * (1 : Matrix (Fin d) (Fin d) ℝ) i j))).congr
      (Filter.Eventually.of_forall fun ω => ?_))
    simp
  rw [integral_sub hint2 (integrable_const _), hmean i j]
  simp

/-- The number of children as a real power of `3` with a natural exponent. -/
theorem card_triadicIndex_cast_pow (j : ℕ) :
    ((triadicIndex d j).card : ℝ) = (3 : ℝ) ^ (d * j) := by
  rw [card_triadicIndex_eq_pow]
  push_cast
  rw [← pow_mul, mul_comm]

/-- The entries of the centred child average. -/
theorem childAvg_sub_apply {ι : Type*} (s : Finset ι) (F : ι → Matrix (Fin d) (Fin d) ℝ)
    (β : ℝ) (hs : s.Nonempty) (i j : Fin d) :
    ((s.card : ℝ)⁻¹ • ∑ y ∈ s, F y - β • (1 : Matrix (Fin d) (Fin d) ℝ)) i j =
      (s.card : ℝ)⁻¹ * ∑ y ∈ s, (F y i j - β * (1 : Matrix (Fin d) (Fin d) ℝ) i j) := by
  have hcard : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  field_simp

/-- The set of children of a triadic cube is nonempty. -/
theorem triadicIndex_nonempty (j : ℕ) : (triadicIndex d j).Nonempty :=
  Finset.card_pos.1 (by rw [card_triadicIndex_eq_pow]; positivity)

/-- **Child-average concentration with an explicit constant**:
`exists_lintegral_childAvg_sub_pow_le` with the constant `C_d (Nm + B₀^{2(2d+2)})`, `C_d` depending
on `d` only (the proof produces `d^{4d+4} C_MZ 2^{4d+3} (Nm + B₀^{4d+4})`, with `C_MZ` from
`exists_child_average_moment_le`). -/
theorem exists_lintegral_childAvg_sub_pow_le_poly :
    ∃ Cd : ℝ, 0 ≤ Cd ∧ ∀ Nm B₀ : ℝ, 0 ≤ Nm → 0 ≤ B₀ →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {c : Ω → Edge d → ℝ} (hc : ∀ ω e, 0 < c ω e), (∀ e, Measurable fun ω => c ω e) →
      ∀ {R : ℝ}, IsEdgeShiftStationary (μ.map c) → FiniteRange R μ c →
      ∀ {ℓ : ℕ}, R < (3 : ℝ) ^ ℓ →
      ∀ {X : (Fin d → Fin d → ℝ) × (Fin d → Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ},
      (∀ i j, Measurable fun P => X P i j) → ∀ {β : ℝ}, |β| ≤ B₀ →
      ∫⁻ ω, ENNReal.ofReal ‖X (coarsePair (c ω) (hc ω) 0 (3 ^ ℓ))‖ ^ (2 * (2 * d + 2)) ∂μ ≤
        ENNReal.ofReal Nm →
      (∀ i j, ∫ ω, X (coarsePair (c ω) (hc ω) 0 (3 ^ ℓ)) i j ∂μ =
        β * (1 : Matrix (Fin d) (Fin d) ℝ) i j) →
      ∀ (z : Site d) (k : ℕ),
      ∫⁻ ω, ENNReal.ofReal ‖((triadicIndex d (k - ℓ)).card : ℝ)⁻¹ •
          ∑ y ∈ triadicIndex d (k - ℓ), X (coarsePair (c ω) (hc ω) (triadicCorner z ℓ y) (3 ^ ℓ)) -
          β • (1 : Matrix (Fin d) (Fin d) ℝ)‖ ^ (2 * (2 * d + 2)) ∂μ ≤
        ENNReal.ofReal (Cd * (Nm + B₀ ^ (2 * (2 * d + 2))) *
          (((3 : ℝ) ^ (d * (k - ℓ)))⁻¹) ^ (2 * d + 2)) := by
  classical
  obtain ⟨Cmz, hCmz0, hmz⟩ := exists_child_average_moment_le.{u_1} (d := d) (2 * d + 2) (by omega)
  refine ⟨(d : ℝ) ^ (2 * d + 1) * ((d : ℝ) ^ (2 * d + 1) * ((d : ℝ) ^ 2 *
    (Cmz * 2 ^ (2 * (2 * d + 2) - 1)))), by positivity, fun Nm B₀ hNm hB₀ => ?_⟩
  set Kφ : ℝ := 2 ^ (2 * (2 * d + 2) - 1) * (Nm + B₀ ^ (2 * (2 * d + 2))) with hKφ
  have hKφ0 : 0 ≤ Kφ := by positivity
  intro Ω _ μ _ c hc hcm R hst hfr ℓ hR X hXm β hβ hXn hmean z k
  set N : ℝ := (3 : ℝ) ^ (d * (k - ℓ)) with hN
  have hNpos : 0 < N := by positivity
  have hcard : ((triadicIndex d (k - ℓ)).card : ℝ) = N := card_triadicIndex_cast_pow _
  have hφm : ∀ i j, Measurable fun P : (Fin d → Fin d → ℝ) × (Fin d → Fin d → ℝ) =>
      X P i j - β * (1 : Matrix (Fin d) (Fin d) ℝ) i j :=
    fun i j => (hXm i j).sub measurable_const
  have hent : ∀ i j, ∫⁻ ω, ENNReal.ofReal ((N⁻¹ * ∑ y ∈ triadicIndex d (k - ℓ),
      (X (coarsePair (c ω) (hc ω) (triadicCorner z ℓ y) (3 ^ ℓ)) i j -
        β * (1 : Matrix (Fin d) (Fin d) ℝ) i j)) ^ (2 * (2 * d + 2))) ∂μ ≤
      ENNReal.ofReal (Cmz * N⁻¹ ^ (2 * d + 2)) * ENNReal.ofReal Kφ := by
    intro i j
    obtain ⟨hmem, hmean0⟩ := memLp_integral_entry_sub hc hcm (m := 2 * d + 2) (by omega) hXm hNm
      hβ hXn hmean i j
    have h1 := hmz (k := k) hc hcm hst hfr hR (hφm i j) hmem hmean0
    have h2 := lintegral_entry_sub_pow_le hc hcm hXm hNm hβ hXn i j
    have hG : Measurable fun s : ℝ => ENNReal.ofReal ((N⁻¹ * s) ^ (2 * (2 * d + 2))) :=
      ENNReal.measurable_ofReal.comp ((measurable_id.const_mul _).pow_const _)
    have h0 := lintegral_comp_sum_coarsePair_triadicCorner hc hcm hst z ℓ (triadicIndex d (k - ℓ))
      (hφm i j) hG
    refine h0.trans_le (h1.trans ?_)
    gcongr
  have hcm' : ∀ y, Measurable fun ω => coarsePair (c ω) (hc ω) (triadicCorner z ℓ y) (3 ^ ℓ) :=
    fun y => measurable_coarsePair hcm hc _ _
  have hTm : ∀ i j, Measurable fun ω => ENNReal.ofReal ((N⁻¹ * ∑ y ∈ triadicIndex d (k - ℓ),
      (X (coarsePair (c ω) (hc ω) (triadicCorner z ℓ y) (3 ^ ℓ)) i j -
        β * (1 : Matrix (Fin d) (Fin d) ℝ) i j)) ^ (2 * (2 * d + 2))) := fun i j =>
    ENNReal.measurable_ofReal.comp (((Finset.measurable_sum _ fun y _ =>
      ((hXm i j).comp (hcm' y)).sub measurable_const).const_mul _).pow_const _)
  have hpt : ∀ ω, ENNReal.ofReal ‖((triadicIndex d (k - ℓ)).card : ℝ)⁻¹ •
        ∑ y ∈ triadicIndex d (k - ℓ), X (coarsePair (c ω) (hc ω) (triadicCorner z ℓ y) (3 ^ ℓ)) -
        β • (1 : Matrix (Fin d) (Fin d) ℝ)‖ ^ (2 * (2 * d + 2)) ≤
      ENNReal.ofReal ((d : ℝ) ^ (2 * d + 1)) * (ENNReal.ofReal ((d : ℝ) ^ (2 * d + 1)) *
        ∑ i, ∑ j, ENNReal.ofReal ((N⁻¹ * ∑ y ∈ triadicIndex d (k - ℓ),
          (X (coarsePair (c ω) (hc ω) (triadicCorner z ℓ y) (3 ^ ℓ)) i j -
            β * (1 : Matrix (Fin d) (Fin d) ℝ) i j)) ^ (2 * (2 * d + 2)))) := by
    intro ω
    rw [← ENNReal.ofReal_pow (norm_nonneg _)]
    have h := norm_pow_le_sum_entries_pow (d := d) (2 * d + 1)
      (((triadicIndex d (k - ℓ)).card : ℝ)⁻¹ •
        ∑ y ∈ triadicIndex d (k - ℓ), X (coarsePair (c ω) (hc ω) (triadicCorner z ℓ y) (3 ^ ℓ)) -
        β • (1 : Matrix (Fin d) (Fin d) ℝ))
    refine (ENNReal.ofReal_le_ofReal h).trans (le_of_eq ?_)
    simp only [childAvg_sub_apply _ _ _ (triadicIndex_nonempty (d := d) (k - ℓ))]
    simp only [hcard]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_sum_of_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        (even_two_mul _).pow_nonneg _]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ => (even_two_mul _).pow_nonneg _]
  calc ∫⁻ ω, ENNReal.ofReal ‖((triadicIndex d (k - ℓ)).card : ℝ)⁻¹ •
          ∑ y ∈ triadicIndex d (k - ℓ), X (coarsePair (c ω) (hc ω) (triadicCorner z ℓ y) (3 ^ ℓ)) -
          β • (1 : Matrix (Fin d) (Fin d) ℝ)‖ ^ (2 * (2 * d + 2)) ∂μ
      ≤ ∫⁻ ω, ENNReal.ofReal ((d : ℝ) ^ (2 * d + 1)) * (ENNReal.ofReal ((d : ℝ) ^ (2 * d + 1)) *
        ∑ i, ∑ j, ENNReal.ofReal ((N⁻¹ * ∑ y ∈ triadicIndex d (k - ℓ),
          (X (coarsePair (c ω) (hc ω) (triadicCorner z ℓ y) (3 ^ ℓ)) i j -
            β * (1 : Matrix (Fin d) (Fin d) ℝ) i j)) ^ (2 * (2 * d + 2)))) ∂μ :=
        lintegral_mono hpt
    _ = ENNReal.ofReal ((d : ℝ) ^ (2 * d + 1)) * (ENNReal.ofReal ((d : ℝ) ^ (2 * d + 1)) *
        ∑ i, ∑ j, ∫⁻ ω, ENNReal.ofReal ((N⁻¹ * ∑ y ∈ triadicIndex d (k - ℓ),
          (X (coarsePair (c ω) (hc ω) (triadicCorner z ℓ y) (3 ^ ℓ)) i j -
            β * (1 : Matrix (Fin d) (Fin d) ℝ) i j)) ^ (2 * (2 * d + 2))) ∂μ) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_finsetSum _ fun i _ => Finset.measurable_sum _ fun j _ => hTm i j]
        congr 2
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [lintegral_finsetSum _ fun j _ => hTm i j]
    _ ≤ ENNReal.ofReal ((d : ℝ) ^ (2 * d + 1)) * (ENNReal.ofReal ((d : ℝ) ^ (2 * d + 1)) *
        ∑ _i : Fin d, ∑ _j : Fin d,
          (ENNReal.ofReal (Cmz * N⁻¹ ^ (2 * d + 2)) * ENNReal.ofReal Kφ)) := by
        gcongr with i _ j _
        exact hent i j
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← ENNReal.ofReal_natCast d, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [hKφ]
        ring

/-- **Concentration of the centred child average in operator norm**:
for a stationary law of range `R < 3^ℓ`, a matrix-valued measurable function `X` of the coarse
pair with `E ‖X(□_ℓ)‖^{4(d+1)} ≤ Nm` and `E X(□_ℓ) = β Id`, `|β| ≤ B₀`, the average over the
children of scale `ℓ` of any translated cube `z + □_k` satisfies
`E ‖avg_Q X(Q) − β Id‖^{4(d+1)} ≤ C 3^{−2(d+1)d(k−ℓ)}`, `C = C(d, Nm, B₀)`
(`exists_child_average_moment_le` entrywise, stationarity, and `‖Z‖² ≤ Σ Z_{ij}²`). -/
theorem exists_lintegral_childAvg_sub_pow_le (Nm B₀ : ℝ) (hNm : 0 ≤ Nm) (hB₀ : 0 ≤ B₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {c : Ω → Edge d → ℝ} (hc : ∀ ω e, 0 < c ω e), (∀ e, Measurable fun ω => c ω e) →
      ∀ {R : ℝ}, IsEdgeShiftStationary (μ.map c) → FiniteRange R μ c →
      ∀ {ℓ : ℕ}, R < (3 : ℝ) ^ ℓ →
      ∀ {X : (Fin d → Fin d → ℝ) × (Fin d → Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ},
      (∀ i j, Measurable fun P => X P i j) → ∀ {β : ℝ}, |β| ≤ B₀ →
      ∫⁻ ω, ENNReal.ofReal ‖X (coarsePair (c ω) (hc ω) 0 (3 ^ ℓ))‖ ^ (2 * (2 * d + 2)) ∂μ ≤
        ENNReal.ofReal Nm →
      (∀ i j, ∫ ω, X (coarsePair (c ω) (hc ω) 0 (3 ^ ℓ)) i j ∂μ =
        β * (1 : Matrix (Fin d) (Fin d) ℝ) i j) →
      ∀ (z : Site d) (k : ℕ),
      ∫⁻ ω, ENNReal.ofReal ‖((triadicIndex d (k - ℓ)).card : ℝ)⁻¹ •
          ∑ y ∈ triadicIndex d (k - ℓ), X (coarsePair (c ω) (hc ω) (triadicCorner z ℓ y) (3 ^ ℓ)) -
          β • (1 : Matrix (Fin d) (Fin d) ℝ)‖ ^ (2 * (2 * d + 2)) ∂μ ≤
        ENNReal.ofReal (C * (((3 : ℝ) ^ (d * (k - ℓ)))⁻¹) ^ (2 * d + 2)) := by
  obtain ⟨Cd, hCd0, hCd⟩ := exists_lintegral_childAvg_sub_pow_le_poly (d := d)
  refine ⟨Cd * (Nm + B₀ ^ (2 * (2 * d + 2))), by positivity, ?_⟩
  intro Ω _ μ _ c hc hcm R hst hfr ℓ hR X hXm β hβ hXn hmean z k
  exact hCd Nm B₀ hNm hB₀ hc hcm hst hfr hR hXm hβ hXn hmean z k

/-- The real exponent `4(d+1)` is the natural exponent `2(2d+2)`. -/
theorem rpow_four_mul_add_one_eq (x : ℝ≥0∞) :
    x ^ (4 * ((d : ℝ) + 1)) = x ^ (2 * (2 * d + 2)) := by
  have h : 4 * ((d : ℝ) + 1) = ((2 * (2 * d + 2) : ℕ) : ℝ) := by push_cast; ring
  rw [h, ENNReal.rpow_natCast]

/-- The operator norm of the centred child average is measurable in the environment. -/
theorem measurable_norm_childAvg_sub {Ω : Type*} [MeasurableSpace Ω] {c : Ω → Edge d → ℝ}
    (hc : ∀ ω e, 0 < c ω e) (hcm : ∀ e, Measurable fun ω => c ω e)
    {X : (Fin d → Fin d → ℝ) × (Fin d → Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    (hXm : ∀ i j, Measurable fun P => X P i j) (z : Site d) (ℓ : ℕ) (Y : Finset (Fin d → ℕ))
    (a β : ℝ) :
    Measurable fun ω => ‖a • ∑ y ∈ Y, X (coarsePair (c ω) (hc ω) (triadicCorner z ℓ y) (3 ^ ℓ)) -
      β • (1 : Matrix (Fin d) (Fin d) ℝ)‖ := by
  refine measurable_norm_of_measurable_entries fun i j => ?_
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  exact (((Finset.measurable_sum _ fun y _ =>
    (hXm i j).comp (measurable_coarsePair hcm hc _ _)).const_mul _)).sub measurable_const

/-- The trace sandwich bounds `max_Q tr B_Q` by `d B₀` plus `d` times the largest deviation of the
child averages from `β Id`. -/
theorem maxTraceB_le_add_mul_sup_childAvg (c : Edge d → ℝ) (hc : ∀ e, 0 < c e) {n k ℓ : ℕ}
    (hℓk : ℓ ≤ k) {β B₀ : ℝ} (hβ : |β| ≤ B₀) :
    maxTraceB c hc n k ≤ d * B₀ + d * (((triadicIndex d (n - k)).sup fun y =>
      (‖((triadicIndex d (k - ℓ)).card : ℝ)⁻¹ • ∑ y' ∈ triadicIndex d (k - ℓ),
        coarseB c (triadicCorner (triadicCorner 0 k y) ℓ y') (3 ^ ℓ) (fun e _ => hc e) -
          β • (1 : Matrix (Fin d) (Fin d) ℝ)‖).toNNReal : ℝ≥0) : ℝ) :=
  sup_toNNReal_le_add_mul _ _ _ (by have := (abs_nonneg β).trans hβ; positivity)
    (Nat.cast_nonneg d) fun y _ => by
    have h := (trace_coarse_le_childAvg c hc (triadicCorner 0 k y) hℓk β).1
    have h2 : (d : ℝ) * β ≤ d * B₀ := mul_le_mul_of_nonneg_left ((le_abs_self β).trans hβ)
      (Nat.cast_nonneg d)
    linarith

/-- The trace sandwich bounds `max_Q tr A_Q` by `d B₀` plus `d` times the largest deviation of the
child averages from `β Id`. -/
theorem maxTraceA_le_add_mul_sup_childAvg (c : Edge d → ℝ) (hc : ∀ e, 0 < c e) {n k ℓ : ℕ}
    (hℓk : ℓ ≤ k) {β B₀ : ℝ} (hβ : |β| ≤ B₀) :
    maxTraceA c hc n k ≤ d * B₀ + d * (((triadicIndex d (n - k)).sup fun y =>
      (‖((triadicIndex d (k - ℓ)).card : ℝ)⁻¹ • ∑ y' ∈ triadicIndex d (k - ℓ),
        coarseA c (triadicCorner (triadicCorner 0 k y) ℓ y') (3 ^ ℓ) (fun e _ => hc e) -
          β • (1 : Matrix (Fin d) (Fin d) ℝ)‖).toNNReal : ℝ≥0) : ℝ) :=
  sup_toNNReal_le_add_mul _ _ _ (by have := (abs_nonneg β).trans hβ; positivity)
    (Nat.cast_nonneg d) fun y _ => by
    have h := (trace_coarse_le_childAvg c hc (triadicCorner 0 k y) hℓk β).2
    have h2 : (d : ℝ) * β ≤ d * B₀ := mul_le_mul_of_nonneg_left ((le_abs_self β).trans hβ)
      (Nat.cast_nonneg d)
    linarith

/-- The concentrated constant: `(3^{d e₁} · CK (3^{d e₂})^{−(2d+2)})^{1/r} =
CK^{1/r} 3^{d e₁/r} 3^{−d e₂/2}` for `r = 4(d+1)`. -/
theorem card_mul_inv_pow_rpow_eq (e₁ e₂ : ℕ) {CK : ℝ} (hCK : 0 ≤ CK) :
    (((triadicIndex d e₁).card : ℝ) * (CK * (((3 : ℝ) ^ (d * e₂))⁻¹) ^ (2 * d + 2))) ^
        (1 / (4 * ((d : ℝ) + 1))) =
      CK ^ (1 / (4 * ((d : ℝ) + 1))) * (3 : ℝ) ^ ((d : ℝ) * (e₁ : ℝ) / (4 * ((d : ℝ) + 1))) *
        (3 : ℝ) ^ (-((d : ℝ) * (e₂ : ℝ) / 2)) := by
  have hr : (0 : ℝ) < 4 * ((d : ℝ) + 1) := by positivity
  have h1 : (((3 : ℝ) ^ (d * e₂))⁻¹) ^ (2 * d + 2) = (3 : ℝ) ^ (-((d : ℝ) * (e₂ : ℝ) *
      (2 * (d : ℝ) + 2))) := by
    rw [inv_pow, ← pow_mul, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
    congr 2
    push_cast
    ring
  rw [h1, card_triadicIndex_cast, Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow hCK (by positivity), ← Real.rpow_mul (by norm_num),
    ← Real.rpow_mul (by norm_num)]
  have h2 : -((d : ℝ) * (e₂ : ℝ) * (2 * (d : ℝ) + 2)) * (1 / (4 * ((d : ℝ) + 1))) =
      -((d : ℝ) * (e₂ : ℝ) / 2) := by
    field_simp
    ring
  rw [h2, one_div, div_eq_mul_inv ((d : ℝ) * (e₁ : ℝ))]
  ring

/-- **The maximal term, crude bound**:
`E[max_Q tr X_Q · jDefect_k] ≤ C 3^{d(n−k)/(4(d+1))}` for `X = A, B` at every scale `k ≤ n`
(Hölder with exponents `4(d+1)` and its dual, the union bound over the `3^{d(n−k)}` subcubes, the
moments of the coarse matrices, and the second moment of `jDefect`). -/
theorem exists_lintegral_maxTrace_mul_jDefect_le (M Q : ℝ) (hM : 1 ≤ M) (hQ : 0 ≤ Q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (c : Ω → Edge d → ℝ) (hc : ∀ ω e, 0 < c ω e), (∀ e, Measurable fun ω => c ω e) →
      MomentBound μ c M 2 →
      MomentBound μ c M (4 * ((d : ℝ) + 1)) → ∀ (n k : ℕ) (p q : Fin d → ℝ), k ≤ n →
      p ⬝ᵥ p ≤ 1 → q ⬝ᵥ q ≤ Q →
      ∫⁻ ω, ENNReal.ofReal (maxTraceB (c ω) (hc ω) n k * jDefect (c ω) (hc ω) n k p q) ∂μ ≤
          ENNReal.ofReal (C * (3 : ℝ) ^ ((d : ℝ) * ((n - k : ℕ) : ℝ) / (4 * ((d : ℝ) + 1)))) ∧
        ∫⁻ ω, ENNReal.ofReal (maxTraceA (c ω) (hc ω) n k * jDefect (c ω) (hc ω) n k p q) ∂μ ≤
          ENNReal.ofReal (C * (3 : ℝ) ^ ((d : ℝ) * ((n - k : ℕ) : ℝ) / (4 * ((d : ℝ) + 1)))) := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hM0 : 0 ≤ M := by linarith
  set Cj : ℝ := (d * M + Q * (d * M) + (1 + Q)) ^ 2 with hCj
  have hr : (2 : ℝ) ≤ 4 * ((d : ℝ) + 1) := by linarith
  have hr1 : (1 : ℝ) ≤ 4 * ((d : ℝ) + 1) := by linarith
  refine ⟨d * (d * M) * Real.sqrt Cj, by positivity, ?_⟩
  intro Ω _ μ _ c hc hcm hm2 hmr n k p q hkn hp hq
  have hjm := measurable_jDefect hcm hc n k p q
  have hj0 := fun ω => jDefect_nonneg (c ω) (hc ω) hkn p q
  have hCj2 := lintegral_sq_jDefect_le hM hQ hc hcm hm2 hkn p q hp hq
  have hK : ∀ y, ∫⁻ ω, ENNReal.ofReal ‖coarseB (c ω) (triadicCorner 0 k y) (3 ^ k)
      (fun e _ => hc ω e)‖ ^ (4 * ((d : ℝ) + 1)) ∂μ ≤
        ENNReal.ofReal ((d * M) ^ (4 * ((d : ℝ) + 1))) := fun y => by
    rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith)]
    exact (lintegral_norm_coarse_pow_le hc hcm hmr hr1 _ (Nat.one_le_pow _ _ (by norm_num))).2
  have hKA : ∀ y, ∫⁻ ω, ENNReal.ofReal ‖coarseA (c ω) (triadicCorner 0 k y) (3 ^ k)
      (fun e _ => hc ω e)‖ ^ (4 * ((d : ℝ) + 1)) ∂μ ≤
        ENNReal.ofReal ((d * M) ^ (4 * ((d : ℝ) + 1))) := fun y => by
    rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith)]
    exact (lintegral_norm_coarse_pow_le hc hcm hmr hr1 _ (Nat.one_le_pow _ _ (by norm_num))).1
  have hfin : ENNReal.ofReal (d * (((triadicIndex d (n - k)).card : ℝ) *
      (d * M) ^ (4 * ((d : ℝ) + 1))) ^ (1 / (4 * ((d : ℝ) + 1))) * Real.sqrt Cj) =
      ENNReal.ofReal (d * (d * M) * Real.sqrt Cj *
        (3 : ℝ) ^ ((d : ℝ) * ((n - k : ℕ) : ℝ) / (4 * ((d : ℝ) + 1)))) := by
    rw [card_mul_rpow_rpow_inv_eq _ (by positivity) (by linarith)]
    congr 1
    ring
  constructor
  · have h := lintegral_mul_le_of_le_add_mul_sup (μ := μ)
      (mt := fun ω => maxTraceB (c ω) (hc ω) n k) hjm hj0 (triadicIndex d (n - k))
      (h := fun ω y => ‖coarseB (c ω) (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc ω e)‖)
      (fun y => (measurable_norm_coarse hc hcm _ _).2) (a := 0) (D := d) le_rfl hd
      (fun ω => maxTraceB_le_mul_sup_norm (c ω) (hc ω) n k) hr (by positivity) (by positivity)
      hK hCj2
    rw [ENNReal.ofReal_zero, zero_mul, zero_add, hfin] at h
    exact h
  · have h := lintegral_mul_le_of_le_add_mul_sup (μ := μ)
      (mt := fun ω => maxTraceA (c ω) (hc ω) n k) hjm hj0 (triadicIndex d (n - k))
      (h := fun ω y => ‖coarseA (c ω) (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc ω e)‖)
      (fun y => (measurable_norm_coarse hc hcm _ _).1) (a := 0) (D := d) le_rfl hd
      (fun ω => maxTraceA_le_mul_sup_norm (c ω) (hc ω) n k) hr (by positivity) (by positivity)
      hKA hCj2
    rw [ENNReal.ofReal_zero, zero_mul, zero_add, hfin] at h
    exact h

/-- The `1/(4(d+1))`-th root of `x^{4(d+1)} + y^{2(2d+2)}` is at most `x + y`. -/
theorem add_pow_rpow_inv_le_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x ^ (4 * ((d : ℝ) + 1)) + y ^ (2 * (2 * d + 2))) ^ (1 / (4 * ((d : ℝ) + 1))) ≤ x + y := by
  have hn : (4 * ((d : ℝ) + 1)) = ((2 * (2 * d + 2) : ℕ) : ℝ) := by push_cast; ring
  rw [hn, Real.rpow_natCast]
  have h := pow_add_pow_le hx hy (n := 2 * (2 * d + 2)) (by omega)
  calc _ ≤ ((x + y) ^ (2 * (2 * d + 2))) ^ (1 / ((2 * (2 * d + 2) : ℕ) : ℝ)) :=
        Real.rpow_le_rpow (by positivity) h (by positivity)
    _ = x + y := by
        rw [one_div, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        rw [mul_inv_cancel₀ (by positivity), Real.rpow_one]

/-- The fluctuation constant of the concentrated maximal bound is at most
`C_d (M (1 + Q) (1 + B₀))²` for `C_d = d (d + 1)² C^{1/(4(d+1))}`, where `C` is the constant of the
polynomial child-average concentration. -/
theorem fluctuation_constant_le_poly {C M Q B₀ : ℝ} (hC : 0 ≤ C) (hM : 1 ≤ M) (hQ : 0 ≤ Q)
    (hB₀ : 0 ≤ B₀) :
    (d : ℝ) * (C * (((d : ℝ) * M) ^ (4 * ((d : ℝ) + 1)) + B₀ ^ (2 * (2 * d + 2)))) ^
        (1 / (4 * ((d : ℝ) + 1))) *
      Real.sqrt ((d * M + Q * (d * M) + (1 + Q)) ^ 2) ≤
    (d : ℝ) * (((d : ℝ) + 1) ^ 2 * C ^ (1 / (4 * ((d : ℝ) + 1)))) *
      (M * (1 + Q) * (1 + B₀)) ^ 2 := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hM0 : 0 ≤ M := by linarith
  have hS : 0 ≤ ((d : ℝ) * M) ^ (4 * ((d : ℝ) + 1)) + B₀ ^ (2 * (2 * d + 2)) := by positivity
  have h1 := add_pow_rpow_inv_le_add (d := d) (mul_nonneg hd hM0) hB₀
  have h2 : (d : ℝ) * M + B₀ ≤ ((d : ℝ) + 1) * (M * (1 + B₀)) := by
    nlinarith [mul_nonneg hd hB₀, mul_nonneg hM0 hB₀, mul_nonneg hd (mul_nonneg hM0 hB₀),
      mul_nonneg hB₀ (sub_nonneg.2 hM)]
  have h3 : (d : ℝ) * M + Q * (d * M) + (1 + Q) ≤ ((d : ℝ) + 1) * (M * (1 + Q)) := by
    nlinarith [mul_nonneg hd hQ, mul_nonneg hQ (sub_nonneg.2 hM), mul_nonneg hd (sub_nonneg.2 hM),
      mul_nonneg (mul_nonneg hd hQ) (sub_nonneg.2 hM)]
  rw [Real.sqrt_sq (by positivity), Real.mul_rpow hC hS]
  have hCr : 0 ≤ C ^ (1 / (4 * ((d : ℝ) + 1))) := by positivity
  have h4 : (1 : ℝ) ≤ (1 + Q) * (1 + B₀) := by nlinarith
  have h5 : M ^ 2 * ((1 + Q) * (1 + B₀)) ≤ M ^ 2 * ((1 + Q) * (1 + B₀)) ^ 2 := by
    gcongr
    nlinarith
  calc _ ≤ (d : ℝ) * (C ^ (1 / (4 * ((d : ℝ) + 1))) * (((d : ℝ) + 1) * (M * (1 + B₀)))) *
        (((d : ℝ) + 1) * (M * (1 + Q))) := by
        gcongr
        exact h1.trans h2
    _ = (d : ℝ) * (((d : ℝ) + 1) ^ 2 * C ^ (1 / (4 * ((d : ℝ) + 1)))) *
        (M ^ 2 * ((1 + Q) * (1 + B₀))) := by ring
    _ ≤ _ := by
        gcongr
        calc M ^ 2 * ((1 + Q) * (1 + B₀)) ≤ M ^ 2 * ((1 + Q) * (1 + B₀)) ^ 2 := h5
          _ = _ := by ring

/-- **The concentrated maximal bound with a polynomial constant**: the second theorem of
`Maximal.lean` with the fluctuation constant `C_d (M(1 + Q)(1 + B₀))^P`, `C_d` and `P` depending
on `d` only (its proof composes the child-average constant with `Nm = (dM)^{4(d+1)}` and the second
moment of `jDefect`, `(dM + Q dM + 1 + Q)²`). -/
theorem exists_lintegral_maxTrace_mul_jDefect_le_conc_poly :
    ∃ Cd : ℝ, ∃ P : ℕ, 0 ≤ Cd ∧ ∀ M Q B₀ : ℝ, 1 ≤ M → 0 ≤ Q → 0 ≤ B₀ →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (c : Ω → Edge d → ℝ) (hc : ∀ ω e, 0 < c ω e), (∀ e, Measurable fun ω => c ω e) →
      IsEdgeShiftStationary (μ.map c) → ∀ {R : ℝ}, FiniteRange R μ c →
      MomentBound μ c M 2 → MomentBound μ c M (4 * ((d : ℝ) + 1)) →
      ∀ a b : ℕ → ℝ,
      (∀ n i j, ∫ ω, triadicA c hc n ω i j ∂μ = a n * (1 : Matrix (Fin d) (Fin d) ℝ) i j ∧
        ∫ ω, triadicB c hc n ω i j ∂μ = b n * (1 : Matrix (Fin d) (Fin d) ℝ) i j) →
      ∀ (n k ℓ : ℕ) (p q : Fin d → ℝ), |a ℓ| ≤ B₀ ∧ |b ℓ| ≤ B₀ → R < (3 : ℝ) ^ ℓ → ℓ ≤ k →
      k ≤ n → p ⬝ᵥ p ≤ 1 → q ⬝ᵥ q ≤ Q →
      ∫⁻ ω, ENNReal.ofReal (maxTraceB (c ω) (hc ω) n k * jDefect (c ω) (hc ω) n k p q) ∂μ ≤
          ENNReal.ofReal (d * B₀) * ∫⁻ ω, ENNReal.ofReal (jDefect (c ω) (hc ω) n k p q) ∂μ +
            ENNReal.ofReal (Cd * (M * (1 + Q) * (1 + B₀)) ^ P *
              (3 : ℝ) ^ ((d : ℝ) * ((n - k : ℕ) : ℝ) / (4 * ((d : ℝ) + 1))) *
              (3 : ℝ) ^ (-((d : ℝ) * ((k - ℓ : ℕ) : ℝ) / 2))) ∧
        ∫⁻ ω, ENNReal.ofReal (maxTraceA (c ω) (hc ω) n k * jDefect (c ω) (hc ω) n k p q) ∂μ ≤
          ENNReal.ofReal (d * B₀) * ∫⁻ ω, ENNReal.ofReal (jDefect (c ω) (hc ω) n k p q) ∂μ +
            ENNReal.ofReal (Cd * (M * (1 + Q) * (1 + B₀)) ^ P *
              (3 : ℝ) ^ ((d : ℝ) * ((n - k : ℕ) : ℝ) / (4 * ((d : ℝ) + 1))) *
              (3 : ℝ) ^ (-((d : ℝ) * ((k - ℓ : ℕ) : ℝ) / 2))) := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  obtain ⟨C1, hC10, hC1⟩ := exists_lintegral_childAvg_sub_pow_le_poly.{u_1} (d := d)
  refine ⟨(d : ℝ) * (((d : ℝ) + 1) ^ 2 * C1 ^ (1 / (4 * ((d : ℝ) + 1)))), 2, by positivity, ?_⟩
  intro M Q B₀ hM hQ hB₀ Ω _ μ _ c hc hcm hst R hfr hm2 hmr a b hab n k ℓ p q hbd hR hℓk hkn hp hq
  have hM0 : 0 ≤ M := by linarith
  set Cj : ℝ := (d * M + Q * (d * M) + (1 + Q)) ^ 2 with hCj
  have hr : (2 : ℝ) ≤ 4 * ((d : ℝ) + 1) := by linarith
  have hr1 : (1 : ℝ) ≤ 4 * ((d : ℝ) + 1) := by linarith
  set Nm : ℝ := ((d : ℝ) * M) ^ (4 * ((d : ℝ) + 1)) with hNm
  have hNm0 : 0 ≤ Nm := by positivity
  set CK : ℝ := C1 * (Nm + B₀ ^ (2 * (2 * d + 2))) with hCKdef
  have hCK0 : 0 ≤ CK := by positivity
  have hflu : (d : ℝ) * CK ^ (1 / (4 * ((d : ℝ) + 1))) * Real.sqrt Cj ≤
      (d : ℝ) * (((d : ℝ) + 1) ^ 2 * C1 ^ (1 / (4 * ((d : ℝ) + 1)))) *
        (M * (1 + Q) * (1 + B₀)) ^ 2 := fluctuation_constant_le_poly hC10 hM hQ hB₀
  have hjm := measurable_jDefect hcm hc n k p q
  have hj0 := fun ω => jDefect_nonneg (c ω) (hc ω) hkn p q
  have hCj2 := lintegral_sq_jDefect_le hM hQ hc hcm hm2 hkn p q hp hq
  have hXmB : ∀ i j, Measurable fun P : (Fin d → Fin d → ℝ) × (Fin d → Fin d → ℝ) =>
      (fun P => (P.2 : Matrix (Fin d) (Fin d) ℝ)) P i j := fun i j =>
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_snd)
  have hXmA : ∀ i j, Measurable fun P : (Fin d → Fin d → ℝ) × (Fin d → Fin d → ℝ) =>
      (fun P => (P.1 : Matrix (Fin d) (Fin d) ℝ)) P i j := fun i j =>
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_fst)
  have hnorm := lintegral_norm_coarse_pow_le hc hcm hmr hr1 (0 : Site d) (L := 3 ^ ℓ)
    (Nat.one_le_pow _ _ (by norm_num))
  rw [ENNReal.ofReal_rpow_of_nonneg (x := (d : ℝ) * M) (by positivity) (by linarith)] at hnorm
  simp only [rpow_four_mul_add_one_eq] at hnorm
  have hKB := fun z : Site d => hC1 Nm B₀ hNm0 hB₀ hc hcm hst hfr hR
    (X := fun P => (P.2 : Matrix (Fin d) (Fin d) ℝ)) hXmB hbd.2 hnorm.2
    (fun i j => (hab ℓ i j).2) z k
  have hKA := fun z : Site d => hC1 Nm B₀ hNm0 hB₀ hc hcm hst hfr hR
    (X := fun P => (P.1 : Matrix (Fin d) (Fin d) ℝ)) hXmA hbd.1 hnorm.1
    (fun i j => (hab ℓ i j).1) z k
  set K : ℝ := CK * (((3 : ℝ) ^ (d * (k - ℓ)))⁻¹) ^ (2 * d + 2) with hK
  have hK0 : 0 ≤ K := by positivity
  have hCj0 : 0 ≤ Cj := by positivity
  have hfin : ENNReal.ofReal (d * (((triadicIndex d (n - k)).card : ℝ) * K) ^
      (1 / (4 * ((d : ℝ) + 1))) * Real.sqrt Cj) =
      ENNReal.ofReal (d * CK ^ (1 / (4 * ((d : ℝ) + 1))) * Real.sqrt Cj *
        (3 : ℝ) ^ ((d : ℝ) * ((n - k : ℕ) : ℝ) / (4 * ((d : ℝ) + 1))) *
        (3 : ℝ) ^ (-((d : ℝ) * ((k - ℓ : ℕ) : ℝ) / 2))) := by
    rw [hK, card_mul_inv_pow_rpow_eq (n - k) (k - ℓ) hCK0]
    congr 1
    ring
  constructor
  · have h := lintegral_mul_le_of_le_add_mul_sup (μ := μ)
      (mt := fun ω => maxTraceB (c ω) (hc ω) n k) hjm hj0 (triadicIndex d (n - k))
      (h := fun ω y => ‖((triadicIndex d (k - ℓ)).card : ℝ)⁻¹ •
        ∑ y' ∈ triadicIndex d (k - ℓ),
          coarseB (c ω) (triadicCorner (triadicCorner 0 k y) ℓ y') (3 ^ ℓ) (fun e _ => hc ω e) -
            b ℓ • (1 : Matrix (Fin d) (Fin d) ℝ)‖)
      (fun y => by exact measurable_norm_childAvg_sub hc hcm hXmB _ ℓ _ _ _)
      (a := d * B₀) (D := d) (by positivity) hd
      (fun ω => maxTraceB_le_add_mul_sup_childAvg (c ω) (hc ω) hℓk hbd.2) hr hK0 hCj0
      (fun y => by
        simp only [rpow_four_mul_add_one_eq]
        exact hKB _) hCj2
    rw [hfin] at h
    refine h.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_))
    gcongr
  · have h := lintegral_mul_le_of_le_add_mul_sup (μ := μ)
      (mt := fun ω => maxTraceA (c ω) (hc ω) n k) hjm hj0 (triadicIndex d (n - k))
      (h := fun ω y => ‖((triadicIndex d (k - ℓ)).card : ℝ)⁻¹ •
        ∑ y' ∈ triadicIndex d (k - ℓ),
          coarseA (c ω) (triadicCorner (triadicCorner 0 k y) ℓ y') (3 ^ ℓ) (fun e _ => hc ω e) -
            a ℓ • (1 : Matrix (Fin d) (Fin d) ℝ)‖)
      (fun y => by exact measurable_norm_childAvg_sub hc hcm hXmA _ ℓ _ _ _)
      (a := d * B₀) (D := d) (by positivity) hd
      (fun ω => maxTraceA_le_add_mul_sup_childAvg (c ω) (hc ω) hℓk hbd.1) hr hK0 hCj0
      (fun y => by
        simp only [rpow_four_mul_add_one_eq]
        exact hKA _) hCj2
    rw [hfin] at h
    refine h.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_))
    gcongr

/-- **The maximal term, concentrated bound**: for a law of range
`R < 3^ℓ` with scalar means bounded by `B₀` and `ℓ ≤ k ≤ n`,
`E[max_Q tr B_Q · jDefect_k] ≤ d B₀ E jDefect_k + C 3^{d(n−k)/(4(d+1))} 3^{−d(k−ℓ)/2}` and the
same for `A`: the trace sandwich at scale `ℓ` with `β = b_ℓ` (resp. `a_ℓ`), the concentration of
the child averages in `L^{4(d+1)}` entrywise (`exists_child_average_moment_le`), the union bound,
and Hölder against the second moment of `jDefect`. -/
theorem exists_lintegral_maxTrace_mul_jDefect_le_conc (M Q B₀ : ℝ) (hM : 1 ≤ M) (hQ : 0 ≤ Q)
    (hB₀ : 0 ≤ B₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (c : Ω → Edge d → ℝ) (hc : ∀ ω e, 0 < c ω e), (∀ e, Measurable fun ω => c ω e) →
      IsEdgeShiftStationary (μ.map c) → ∀ {R : ℝ}, FiniteRange R μ c →
      MomentBound μ c M 2 → MomentBound μ c M (4 * ((d : ℝ) + 1)) →
      ∀ a b : ℕ → ℝ,
      (∀ n i j, ∫ ω, triadicA c hc n ω i j ∂μ = a n * (1 : Matrix (Fin d) (Fin d) ℝ) i j ∧
        ∫ ω, triadicB c hc n ω i j ∂μ = b n * (1 : Matrix (Fin d) (Fin d) ℝ) i j) →
      ∀ (n k ℓ : ℕ) (p q : Fin d → ℝ), |a ℓ| ≤ B₀ ∧ |b ℓ| ≤ B₀ → R < (3 : ℝ) ^ ℓ → ℓ ≤ k →
      k ≤ n →
      p ⬝ᵥ p ≤ 1 → q ⬝ᵥ q ≤ Q →
      ∫⁻ ω, ENNReal.ofReal (maxTraceB (c ω) (hc ω) n k * jDefect (c ω) (hc ω) n k p q) ∂μ ≤
          ENNReal.ofReal (d * B₀) * ∫⁻ ω, ENNReal.ofReal (jDefect (c ω) (hc ω) n k p q) ∂μ +
            ENNReal.ofReal (C * (3 : ℝ) ^ ((d : ℝ) * ((n - k : ℕ) : ℝ) / (4 * ((d : ℝ) + 1))) *
              (3 : ℝ) ^ (-((d : ℝ) * ((k - ℓ : ℕ) : ℝ) / 2))) ∧
        ∫⁻ ω, ENNReal.ofReal (maxTraceA (c ω) (hc ω) n k * jDefect (c ω) (hc ω) n k p q) ∂μ ≤
          ENNReal.ofReal (d * B₀) * ∫⁻ ω, ENNReal.ofReal (jDefect (c ω) (hc ω) n k p q) ∂μ +
            ENNReal.ofReal (C * (3 : ℝ) ^ ((d : ℝ) * ((n - k : ℕ) : ℝ) / (4 * ((d : ℝ) + 1))) *
              (3 : ℝ) ^ (-((d : ℝ) * ((k - ℓ : ℕ) : ℝ) / 2))) := by
  obtain ⟨Cd, P, hCd0, hCd⟩ := exists_lintegral_maxTrace_mul_jDefect_le_conc_poly (d := d)
  refine ⟨Cd * (M * (1 + Q) * (1 + B₀)) ^ P, by positivity, ?_⟩
  intro Ω _ μ _ c hc hcm hst R hfr hm2 hmr a b hab n k ℓ p q hbd hR hℓk hkn hp hq
  exact hCd M Q B₀ hM hQ hB₀ μ c hc hcm hst hfr hm2 hmr a b hab n k ℓ p q hbd hR hℓk hkn hp hq

end LatticeHC

end
