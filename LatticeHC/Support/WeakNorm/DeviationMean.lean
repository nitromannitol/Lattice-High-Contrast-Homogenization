import LatticeHC.Model.CoarseMoments
import LatticeHC.Support.AppendixA.CoarseLaw
import LatticeHC.Support.WeakNorm.Multiscale

/-!
# The expected deviation terms of the children bound

For a unit vector `p`, `q = b_n^{-1}p` and the subcubes `Q` of scale `k` of `□_n`, `E avg_Q|B_Q q −
p|² ≤ (2/b_n²) v_k + 2(b_k/b_n − 1)²` and `E avg_Q|q − A_Q p|² ≤ 2v_k + 2(a_k − b_n^{-1})²`, with
`v_k` the coarse deviation: split off the deviation of the coarse matrix from its scalar mean, bound
it in operator norm, and move each subcube to `□_k` by stationarity.
-/

open LatticeProb Matrix Finset MeasureTheory
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- The parallelogram inequality `|u + v|² ≤ 2 |u|² + 2 |v|²` for the dot product. -/
theorem add_dotProduct_self_le (u v : Fin d → ℝ) :
    (u + v) ⬝ᵥ (u + v) ≤ 2 * (u ⬝ᵥ u) + 2 * (v ⬝ᵥ v) := by
  have h : 0 ≤ (u - v) ⬝ᵥ (u - v) := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  simp only [add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub] at h ⊢
  rw [dotProduct_comm v u] at h ⊢
  linarith

/-- For a unit vector `p`, `|Z p|² ≤ ‖Z‖²` in the `L²` operator norm. -/
theorem mulVec_dotProduct_self_le_opNorm_sq (Z : Matrix (Fin d) (Fin d) ℝ) (p : Fin d → ℝ)
    (hp : p ⬝ᵥ p = 1) : (Z *ᵥ p) ⬝ᵥ (Z *ᵥ p) ≤ ‖Z‖ ^ 2 := by
  have h := Matrix.l2_opNorm_mulVec Z (WithLp.toLp 2 p)
  have h1 : ‖(WithLp.toLp 2 p : EuclideanSpace ℝ (Fin d))‖ = 1 := by
    have h2 := norm_toLp_sq p
    rw [hp] at h2
    have h3 : 0 ≤ ‖(WithLp.toLp 2 p : EuclideanSpace ℝ (Fin d))‖ := norm_nonneg _
    nlinarith
  rw [h1, mul_one] at h
  have h4 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [← norm_toLp_sq]
  exact h4

/-- The pointwise bound `|B (β p) − p|² ≤ 2 β² ‖B − b‖² + 2 (β b − 1)²` for a unit vector `p`. -/
theorem coarseB_deviation_dotProduct_le (B : Matrix (Fin d) (Fin d) ℝ) (b β : ℝ) (p : Fin d → ℝ)
    (hp : p ⬝ᵥ p = 1) :
    (B *ᵥ (β • p) - p) ⬝ᵥ (B *ᵥ (β • p) - p) ≤
      2 * β ^ 2 * ‖B - b • (1 : Matrix (Fin d) (Fin d) ℝ)‖ ^ 2 + 2 * (β * b - 1) ^ 2 := by
  have h1 : B *ᵥ (β • p) - p =
      β • ((B - b • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ p) + (β * b - 1) • p := by
    ext i
    simp [Matrix.sub_mulVec, Matrix.mulVec_smul, Matrix.smul_mulVec, mul_comm]
    ring
  have h2 := mulVec_dotProduct_self_le_opNorm_sq (B - b • (1 : Matrix (Fin d) (Fin d) ℝ)) p hp
  rw [h1]
  refine (add_dotProduct_self_le _ _).trans ?_
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, hp]
  nlinarith [sq_nonneg β]

/-- The pointwise bound `|β p − A p|² ≤ 2 (a − β)² + 2 ‖A − a‖²` for a unit vector `p`. -/
theorem coarseA_deviation_dotProduct_le (A : Matrix (Fin d) (Fin d) ℝ) (a β : ℝ)
    (p : Fin d → ℝ) (hp : p ⬝ᵥ p = 1) :
    (β • p - A *ᵥ p) ⬝ᵥ (β • p - A *ᵥ p) ≤
      2 * (a - β) ^ 2 + 2 * ‖A - a • (1 : Matrix (Fin d) (Fin d) ℝ)‖ ^ 2 := by
  have h1 : β • p - A *ᵥ p =
      (β - a) • p + (-1 : ℝ) • ((A - a • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ p) := by
    ext i
    simp [Matrix.sub_mulVec, Matrix.smul_mulVec, sub_mul]
  have h2 := mulVec_dotProduct_self_le_opNorm_sq (A - a • (1 : Matrix (Fin d) (Fin d) ℝ)) p hp
  rw [h1]
  refine (add_dotProduct_self_le _ _).trans ?_
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, hp]
  nlinarith [sq_nonneg β]

/-- **Averaging a pointwise bound over a finite index set.** If `f y ≤ κ (M y)² + γ` pointwise and
`E ofReal(M y)² = V` for each `y ∈ s`, then `E ofReal(avg_y f y) ≤ ofReal κ * V + ofReal γ`. -/
theorem lintegral_ofReal_avg_le_of_lintegral_eq {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {s : Finset ι} (hs : s.Nonempty)
    {f M : ι → Ω → ℝ} {κ γ : ℝ} (hκ : 0 ≤ κ) (hγ : 0 ≤ γ)
    (hM : ∀ y ∈ s, Measurable (M y)) (hM0 : ∀ y ∈ s, ∀ ω, 0 ≤ M y ω)
    (hf : ∀ y ∈ s, ∀ ω, f y ω ≤ κ * M y ω ^ 2 + γ) {V : ENNReal}
    (hV : ∀ y ∈ s, ∫⁻ ω, ENNReal.ofReal (M y ω) ^ 2 ∂μ = V) :
    ∫⁻ ω, ENNReal.ofReal ((s.card : ℝ)⁻¹ * ∑ y ∈ s, f y ω) ∂μ ≤
      ENNReal.ofReal κ * V + ENNReal.ofReal γ := by
  have hcard : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have hpt : ∀ ω, ENNReal.ofReal ((s.card : ℝ)⁻¹ * ∑ y ∈ s, f y ω) ≤
      ENNReal.ofReal ((s.card : ℝ)⁻¹) *
        ∑ y ∈ s, (ENNReal.ofReal κ * ENNReal.ofReal (M y ω) ^ 2 + ENNReal.ofReal γ) := by
    intro ω
    calc ENNReal.ofReal ((s.card : ℝ)⁻¹ * ∑ y ∈ s, f y ω)
        ≤ ENNReal.ofReal ((s.card : ℝ)⁻¹ * ∑ y ∈ s, (κ * M y ω ^ 2 + γ)) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun y hy => hf y hy ω) (inv_nonneg.2 hcard.le))
      _ = ENNReal.ofReal ((s.card : ℝ)⁻¹) *
          ∑ y ∈ s, (ENNReal.ofReal κ * ENNReal.ofReal (M y ω) ^ 2 + ENNReal.ofReal γ) := by
          rw [ENNReal.ofReal_mul (inv_nonneg.2 hcard.le),
            ENNReal.ofReal_sum_of_nonneg fun y hy => by
              have := hM0 y hy ω
              positivity]
          refine congrArg _ (Finset.sum_congr rfl fun y hy => ?_)
          rw [ENNReal.ofReal_add (by have := hM0 y hy ω; positivity) hγ,
            ENNReal.ofReal_mul hκ, ENNReal.ofReal_pow (hM0 y hy ω)]
  have hmeas : ∀ y ∈ s, Measurable fun ω =>
      ENNReal.ofReal κ * ENNReal.ofReal (M y ω) ^ 2 + ENNReal.ofReal γ := fun y hy =>
    ((ENNReal.measurable_ofReal.comp (hM y hy)).pow_const 2).const_mul _ |>.add_const _
  have hterm : ∀ y ∈ s, ∫⁻ ω, (ENNReal.ofReal κ * ENNReal.ofReal (M y ω) ^ 2 +
      ENNReal.ofReal γ) ∂μ = ENNReal.ofReal κ * V + ENNReal.ofReal γ := by
    intro y hy
    have hmy : Measurable fun ω => ENNReal.ofReal (M y ω) ^ 2 :=
      (ENNReal.measurable_ofReal.comp (hM y hy)).pow_const 2
    rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ hmy, hV y hy,
      lintegral_const, measure_univ, mul_one]
  calc ∫⁻ ω, ENNReal.ofReal ((s.card : ℝ)⁻¹ * ∑ y ∈ s, f y ω) ∂μ
      ≤ ∫⁻ ω, ENNReal.ofReal ((s.card : ℝ)⁻¹) *
        ∑ y ∈ s, (ENNReal.ofReal κ * ENNReal.ofReal (M y ω) ^ 2 + ENNReal.ofReal γ) ∂μ :=
        lintegral_mono hpt
    _ = ENNReal.ofReal ((s.card : ℝ)⁻¹) *
        ∑ y ∈ s, ∫⁻ ω, (ENNReal.ofReal κ * ENNReal.ofReal (M y ω) ^ 2 +
          ENNReal.ofReal γ) ∂μ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum _ hmeas]
    _ = ENNReal.ofReal ((s.card : ℝ)⁻¹) *
        ∑ y ∈ s, (ENNReal.ofReal κ * V + ENNReal.ofReal γ) := by
        rw [Finset.sum_congr rfl hterm]
    _ = ENNReal.ofReal κ * V + ENNReal.ofReal γ := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ENNReal.ofReal_inv_of_pos hcard,
          ENNReal.ofReal_natCast, ENNReal.inv_mul_cancel (by exact_mod_cast hs.card_pos.ne')
            (ENNReal.natCast_ne_top _), one_mul]

/-- A measurable function of the pair of coarse-grained matrices of a cube is a measurable
function of the conductances. -/
theorem measurable_comp_coarse_pair {Ω : Type*} [MeasurableSpace Ω] {c : Ω → Edge d → ℝ}
    (hcm : ∀ e, Measurable fun ω => c ω e) (hc : ∀ ω e, 0 < c ω e) (z : Site d) (L : ℕ)
    {β : Type*} [MeasurableSpace β]
    {G : (Fin d → Fin d → ℝ) × (Fin d → Fin d → ℝ) → β} (hG : Measurable G) :
    Measurable fun ω => G (coarseA (c ω) z L (fun e _ => hc ω e),
      coarseB (c ω) z L (fun e _ => hc ω e)) :=
  hG.comp (Measurable.prodMk
    (measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j =>
      measurable_coarseA_cube hcm hc z L i j)
    (measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j =>
      measurable_coarseB_cube hcm hc z L i j))

/-- The larger of the operator-norm deviations of a pair of matrices from the scalar matrices
`a • 1` and `b • 1` is a measurable function of the pair. -/
theorem measurable_max_opNorm_sub_smul_one (a b : ℝ) :
    Measurable fun P : (Fin d → Fin d → ℝ) × (Fin d → Fin d → ℝ) =>
      max ‖(Matrix.of P.1 : Matrix (Fin d) (Fin d) ℝ) - a • (1 : Matrix (Fin d) (Fin d) ℝ)‖
        ‖(Matrix.of P.2 : Matrix (Fin d) (Fin d) ℝ) - b • (1 : Matrix (Fin d) (Fin d) ℝ)‖ := by
  have h1 : Continuous fun P : (Fin d → Fin d → ℝ) × (Fin d → Fin d → ℝ) =>
      (Matrix.of P.1 : Matrix (Fin d) (Fin d) ℝ) := continuous_fst
  have h2 : Continuous fun P : (Fin d → Fin d → ℝ) × (Fin d → Fin d → ℝ) =>
      (Matrix.of P.2 : Matrix (Fin d) (Fin d) ℝ) := continuous_snd
  exact ((h1.sub continuous_const).norm.max (h2.sub continuous_const).norm).measurable

/-- **The expected deviation terms of the children bound**: for a unit vector `p`, `q = b_n^{-1} p`
and the subcubes `Q` of scale `k` of `□_n`, `E avg_Q |B_Q q − p|² ≤ (2/b_n²) v_k + 2(b_k/b_n − 1)²`
and `E avg_Q |q − A_Q p|² ≤ 2 v_k + 2(a_k − b_n^{-1})²`, with `v_k = coarseDeviation`: write
`B_Q q − p = b_n^{-1}(B_Q − b_k)p + (b_k/b_n − 1)p` and
`q − A_Q p = (b_n^{-1} − a_k)p − (A_Q − a_k)p`,
bound `|(Z)p| ≤ ‖Z‖` in the operator norm, and move each `Q` to `□_k` by stationarity. -/
theorem lintegral_avg_deviation_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {c : Ω → Edge d → ℝ} (hc : ∀ ω e, 0 < c ω e)
    (hcm : ∀ e, Measurable fun ω => c ω e) (hst : IsEdgeShiftStationary (μ.map c))
    (a b : ℕ → ℝ) {n k : ℕ} (p : Fin d → ℝ) (hp : p ⬝ᵥ p = 1) :
    ∫⁻ ω, ENNReal.ofReal (((triadicIndex d (n - k)).card : ℝ)⁻¹ *
        ∑ y ∈ triadicIndex d (n - k),
          (coarseB (c ω) (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc ω e) *ᵥ
              ((b n)⁻¹ • p) - p) ⬝ᵥ
            (coarseB (c ω) (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc ω e) *ᵥ
              ((b n)⁻¹ • p) - p)) ∂μ ≤
        ENNReal.ofReal (2 / b n ^ 2) * coarseDeviation μ c hc a b k +
          ENNReal.ofReal (2 * (b k / b n - 1) ^ 2) ∧
      ∫⁻ ω, ENNReal.ofReal (((triadicIndex d (n - k)).card : ℝ)⁻¹ *
        ∑ y ∈ triadicIndex d (n - k),
          ((b n)⁻¹ • p - coarseA (c ω) (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc ω e) *ᵥ p) ⬝ᵥ
            ((b n)⁻¹ • p -
              coarseA (c ω) (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc ω e) *ᵥ p)) ∂μ ≤
        2 * coarseDeviation μ c hc a b k + ENNReal.ofReal (2 * (a k - (b n)⁻¹) ^ 2) := by
  have hn : (triadicIndex d (n - k)).Nonempty :=
    ⟨fun _ => 0, by simp [triadicIndex]⟩
  set G : (Fin d → Fin d → ℝ) × (Fin d → Fin d → ℝ) → ℝ := fun P =>
    max ‖(Matrix.of P.1 : Matrix (Fin d) (Fin d) ℝ) - a k • (1 : Matrix (Fin d) (Fin d) ℝ)‖
      ‖(Matrix.of P.2 : Matrix (Fin d) (Fin d) ℝ) - b k • (1 : Matrix (Fin d) (Fin d) ℝ)‖
    with hG
  have hGm : Measurable G := measurable_max_opNorm_sub_smul_one (a k) (b k)
  have hG0 : ∀ P, 0 ≤ G P := fun P => le_max_of_le_left (norm_nonneg _)
  have hFm : Measurable fun P => ENNReal.ofReal (G P) ^ 2 :=
    (ENNReal.measurable_ofReal.comp hGm).pow_const 2
  have hV : ∀ y ∈ triadicIndex d (n - k), ∫⁻ ω, ENNReal.ofReal
      (G (coarseA (c ω) (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc ω e),
        coarseB (c ω) (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc ω e))) ^ 2 ∂μ =
      coarseDeviation μ c hc a b k := by
    intro y _
    exact lintegral_coarse_shift hc hcm hst (triadicCorner 0 k y) (3 ^ k) hFm
  have hMm : ∀ y ∈ triadicIndex d (n - k), Measurable fun ω =>
      G (coarseA (c ω) (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc ω e),
        coarseB (c ω) (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc ω e)) := fun y _ =>
    measurable_comp_coarse_pair hcm hc _ _ hGm
  have hM0 : ∀ y ∈ triadicIndex d (n - k), ∀ ω,
      0 ≤ G (coarseA (c ω) (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc ω e),
        coarseB (c ω) (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc ω e)) :=
    fun y _ ω => hG0 _
  refine ⟨?_, ?_⟩
  · refine lintegral_ofReal_avg_le_of_lintegral_eq hn (by positivity) (by positivity) hMm hM0
      (fun y hy ω => ?_) hV
    have h1 := coarseB_deviation_dotProduct_le
      (coarseB (c ω) (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc ω e)) (b k) (b n)⁻¹ p hp
    have h2 : ‖coarseB (c ω) (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc ω e) -
        b k • (1 : Matrix (Fin d) (Fin d) ℝ)‖ ^ 2 ≤
        G (coarseA (c ω) (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc ω e),
          coarseB (c ω) (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc ω e)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) 2
    have h3 : 2 / b n ^ 2 = 2 * ((b n)⁻¹) ^ 2 := by rw [inv_pow, div_eq_mul_inv]
    have h4 : (b n)⁻¹ * b k - 1 = b k / b n - 1 := by rw [div_eq_inv_mul]
    rw [h3, ← h4]
    refine h1.trans ?_
    have : 0 ≤ 2 * ((b n)⁻¹) ^ 2 := by positivity
    nlinarith
  · refine le_of_le_of_eq (lintegral_ofReal_avg_le_of_lintegral_eq hn (by norm_num : (0 : ℝ) ≤ 2)
      (by positivity : 0 ≤ 2 * (a k - (b n)⁻¹) ^ 2) hMm hM0 (fun y hy ω => ?_) hV) ?_
    · have h1 := coarseA_deviation_dotProduct_le
        (coarseA (c ω) (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc ω e)) (a k) (b n)⁻¹ p hp
      have h2 : ‖coarseA (c ω) (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc ω e) -
          a k • (1 : Matrix (Fin d) (Fin d) ℝ)‖ ^ 2 ≤
          G (coarseA (c ω) (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc ω e),
            coarseB (c ω) (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc ω e)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) 2
      linarith
    · rw [ENNReal.ofReal_ofNat]

end LatticeHC

end
