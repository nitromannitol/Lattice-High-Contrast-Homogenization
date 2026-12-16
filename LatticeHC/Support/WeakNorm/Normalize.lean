import LatticeHC.Support.WeakNorm.MeansGlue

/-!
# Normalization of a law of finite range

Dividing the conductances by `D ∈
[M⁻¹, M]` gives a law of range `R` with constant `M²`; with `D₀ = (a_{n₀}/b_{n₀})^{1/2}` the
normalized means are `a_k/D₀`, `D₀ b_k`, equal at `n₀` to `σ = (a_{n₀} b_{n₀})^{1/2}`, and lie in
`[σ^{-1}, σ]` for `k ≥ n₀` (e:FR-normalized).
-/

open LatticeProb Matrix MeasureTheory

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- A deterministic map `g` commuting with a measurable symmetry `T` transfers the invariance
`ν.map T = ν` of a law `ν` to the invariance of `ν.map g`. -/
theorem map_map_eq_of_comm {α : Type*} [MeasurableSpace α] {ν : Measure α} {g T : α → α}
    (hg : Measurable g) (hT : Measurable T) (hcomm : ∀ x, T (g x) = g (T x))
    (hν : ν.map T = ν) : (ν.map g).map T = ν.map g := by
  rw [Measure.map_map hT hg]
  have h : T ∘ g = g ∘ T := funext hcomm
  rw [h, ← Measure.map_map hg hT, hν]

/-- The pointwise moment bound for a rescaled positive value: if `M⁻¹ ≤ D ≤ M`, then
`(x/D)^{P} + (x/D)^{-P} ≤ M^P (x^P + x^{-P})` in `ℝ≥0∞`. -/
theorem ofReal_div_rpow_add_le {M D x P : ℝ} (hM : 0 < M) (hD : M⁻¹ ≤ D ∧ D ≤ M)
    (hx : 0 < x) (hP : 0 < P) :
    ENNReal.ofReal (x / D) ^ P + ENNReal.ofReal (x / D) ^ (-P) ≤
      ENNReal.ofReal (M ^ P) * (ENNReal.ofReal x ^ P + ENNReal.ofReal x ^ (-P)) := by
  have hDpos : 0 < D := lt_of_lt_of_le (inv_pos.2 hM) hD.1
  have hxD : 0 < x / D := div_pos hx hDpos
  have hMP : 0 < M ^ P := Real.rpow_pos_of_pos hM P
  have hinv : D⁻¹ ≤ M := (inv_le_comm₀ hDpos hM).2 hD.1
  have hDi : 0 ≤ D⁻¹ := inv_nonneg.2 hDpos.le
  have h1 : (x / D) ^ P ≤ M ^ P * x ^ P := by
    have h2 : D⁻¹ ^ P ≤ M ^ P := Real.rpow_le_rpow hDi hinv hP.le
    have h5 := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hx.le P)
    rw [div_eq_mul_inv, Real.mul_rpow hx.le hDi]
    linarith
  have h3 : (x / D) ^ (-P) ≤ M ^ P * x ^ (-P) := by
    have h4 : D ^ P ≤ M ^ P := Real.rpow_le_rpow hDpos.le hD.2 hP.le
    have h6 : D⁻¹ ^ (-P) = D ^ P := by
      rw [Real.rpow_neg hDi, Real.inv_rpow hDpos.le, inv_inv]
    have h5 := mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hx.le (-P))
    rw [div_eq_mul_inv, Real.mul_rpow hx.le hDi, h6]
    linarith
  rw [ENNReal.ofReal_rpow_of_pos hxD, ENNReal.ofReal_rpow_of_pos hxD,
    ENNReal.ofReal_rpow_of_pos hx, ENNReal.ofReal_rpow_of_pos hx, ← ENNReal.ofReal_add
      (Real.rpow_nonneg hxD.le _) (Real.rpow_nonneg hxD.le _),
    ← ENNReal.ofReal_add (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg hx.le _),
    ← ENNReal.ofReal_mul hMP.le]
  exact ENNReal.ofReal_le_ofReal (by nlinarith)

/-- Scaling the field by `t` scales `A_□` by `t`, with arbitrary positivity proofs. -/
theorem coarseA_eq_smul_of_eq_mul (c c' : Edge d → ℝ) (z : Site d) (L : ℕ)
    (hc : ∀ e ∈ edgesOf z L, 0 < c e) (hc' : ∀ e ∈ edgesOf z L, 0 < c' e) {t : ℝ} (ht : 0 < t)
    (h : ∀ e, c' e = t * c e) : coarseA c' z L hc' = t • coarseA c z L hc := by
  obtain rfl : c' = fun e => t * c e := funext h
  exact coarseA_smul c z L hc ht

/-- Scaling the field by `t` scales `B_□` by `t⁻¹`, with arbitrary positivity proofs. -/
theorem coarseB_eq_smul_of_eq_mul (c c' : Edge d → ℝ) (z : Site d) (L : ℕ)
    (hc : ∀ e ∈ edgesOf z L, 0 < c e) (hc' : ∀ e ∈ edgesOf z L, 0 < c' e) {t : ℝ} (ht : 0 < t)
    (h : ∀ e, c' e = t * c e) : coarseB c' z L hc' = t⁻¹ • coarseB c z L hc := by
  obtain rfl : c' = fun e => t * c e := funext h
  exact coarseB_smul c z L hc ht

/-- **Scaling a law of finite range**: if `c`
is a law of range `R` with constant `M ≥ 1` and `D ∈ [M⁻¹, M]`, then `c / D` is a law of range `R`
with constant `M²` (symmetries and independence are preserved by a deterministic scaling, and the
moments of `(c/D)^{±1}` gain a factor at most `M`). -/
theorem isFiniteRangeLaw_div {M R : ℝ} (hM : 1 ≤ M) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (c : Ω → Edge d → ℝ)
    (hcm : ∀ e, Measurable fun ω => c ω e) (hc : ∀ ω e, 0 < c ω e)
    (h : IsFiniteRangeLaw d M R μ c) (D : ℝ) (hD : M⁻¹ ≤ D ∧ D ≤ M) :
    IsFiniteRangeLaw d (M ^ 2) R μ (fun ω e => c ω e / D) := by
  obtain ⟨hst, ⟨hperm, hrefl⟩, hfr, hmom⟩ := h
  have hM0 : 0 < M := by linarith
  have hcmeas : Measurable c := measurable_pi_iff.2 hcm
  have hg : Measurable (fun (φ : Edge d → ℝ) (e : Edge d) => φ e / D) :=
    measurable_pi_iff.2 fun e => by fun_prop
  have hmap : μ.map (fun ω e => c ω e / D) =
      (μ.map c).map (fun (φ : Edge d → ℝ) (e : Edge d) => φ e / D) := by
    rw [Measure.map_map hg hcmeas]
    rfl
  have hP : 0 < momentExp d := momentExp_pos d
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro x
    rw [hmap]
    exact map_map_eq_of_comm hg (measurable_pi_iff.2 fun e => measurable_pi_apply _)
      (fun φ => rfl) (hst x)
  · intro σ
    rw [hmap]
    exact map_map_eq_of_comm hg (measurable_pi_iff.2 fun e => measurable_pi_apply _)
      (fun φ => rfl) (hperm σ)
  · intro k
    rw [hmap]
    exact map_map_eq_of_comm hg (measurable_pi_iff.2 fun e => measurable_pi_apply _)
      (fun φ => rfl) (hrefl k)
  · intro n E hE
    refine (hfr n E hE).comp (fun k (v : E k → ℝ) (e : E k) => v e / D) fun k => ?_
    refine measurable_pi_iff.2 fun e => ?_
    fun_prop
  · intro e
    beta_reduce
    calc (∫⁻ ω, ENNReal.ofReal (c ω e / D) ^ momentExp d +
          ENNReal.ofReal (c ω e / D) ^ (-momentExp d) ∂μ) ^ (1 / momentExp d)
        ≤ (ENNReal.ofReal (M ^ momentExp d) * ∫⁻ ω, ENNReal.ofReal (c ω e) ^ momentExp d +
          ENNReal.ofReal (c ω e) ^ (-momentExp d) ∂μ) ^ (1 / momentExp d) := by
          gcongr
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact lintegral_mono fun ω => ofReal_div_rpow_add_le hM0 hD (hc ω e) hP
      _ = ENNReal.ofReal (M ^ momentExp d) ^ (1 / momentExp d) *
          (∫⁻ ω, ENNReal.ofReal (c ω e) ^ momentExp d +
            ENNReal.ofReal (c ω e) ^ (-momentExp d) ∂μ) ^ (1 / momentExp d) :=
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
      _ ≤ ENNReal.ofReal M * ENNReal.ofReal M := by
          gcongr
          · rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hM0 _), ← Real.rpow_mul hM0.le,
              mul_one_div_cancel hP.ne', Real.rpow_one]
          · exact hmom e
      _ = ENNReal.ofReal (M ^ 2) := by
          rw [← ENNReal.ofReal_mul hM0.le]
          congr 1
          ring

/-- **The normalized means** (e:FR-normalized): for `c' = c/D₀`,
`D₀ = (a_{n₀}/b_{n₀})^{1/2}`, the means are `a'_k = a_k/D₀`, `b'_k = D₀ b_k`, so
`a'_{n₀} = b'_{n₀} = σ` with `σ² = a_{n₀} b_{n₀}`, and `σ^{-1} ≤ a'_k, b'_k ≤ σ` for `k ≥ n₀`
(`A(c/D) = A(c)/D`, `B(c/D) = D B(c)`, monotone means and `a_k b_k ≥ 1`). -/
theorem normalized_means (hd : 1 ≤ d) {M R : ℝ} (hM : 1 ≤ M) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (c : Ω → Edge d → ℝ) (hc : ∀ ω e, 0 < c ω e)
    (hcm : ∀ e, Measurable fun ω => c ω e) (h : IsFiniteRangeLaw d M R μ c) (a b : ℕ → ℝ)
    (hab : ∀ n i j, ∫ ω, triadicA c hc n ω i j ∂μ = a n * (1 : Matrix (Fin d) (Fin d) ℝ) i j ∧
      ∫ ω, triadicB c hc n ω i j ∂μ = b n * (1 : Matrix (Fin d) (Fin d) ℝ) i j)
    (n₀ : ℕ) (c' : Ω → Edge d → ℝ) (hc' : ∀ ω e, 0 < c' ω e)
    (hcc' : ∀ ω e, c' ω e = c ω e / Real.sqrt (a n₀ / b n₀)) (a' b' : ℕ → ℝ)
    (hab' : ∀ n i j,
      ∫ ω, triadicA c' hc' n ω i j ∂μ = a' n * (1 : Matrix (Fin d) (Fin d) ℝ) i j ∧
      ∫ ω, triadicB c' hc' n ω i j ∂μ = b' n * (1 : Matrix (Fin d) (Fin d) ℝ) i j) :
    (∀ k, a' k = a k / Real.sqrt (a n₀ / b n₀) ∧ b' k = Real.sqrt (a n₀ / b n₀) * b k) ∧
      a' n₀ = b' n₀ ∧ a' n₀ ^ 2 = a n₀ * b n₀ ∧ 0 < a' n₀ ∧
      ∀ k, n₀ ≤ k → (a' n₀)⁻¹ ≤ a' k ∧ a' k ≤ a' n₀ ∧ (a' n₀)⁻¹ ≤ b' k ∧ b' k ≤ a' n₀ := by
  have hM0 : 0 < M := by linarith
  obtain ⟨hbd, hant, hantb⟩ :=
    scalar_means_bounds_and_antitone_of_eq_mul_one hd hM0 μ c hc hcm h a b hab
  have han : ∀ n, 0 < a n := fun n => lt_of_lt_of_le (inv_pos.2 hM0) (hbd n).1
  have hbn : ∀ n, 0 < b n := fun n => lt_of_lt_of_le (inv_pos.2 hM0) (hbd n).2.2.1
  have hq : 0 < a n₀ / b n₀ := div_pos (han n₀) (hbn n₀)
  generalize hs : Real.sqrt (a n₀ / b n₀) = s at hcc'
  have hspos : 0 < s := hs ▸ Real.sqrt_pos.2 hq
  have hs2 : s ^ 2 = a n₀ / b n₀ := hs ▸ Real.sq_sqrt hq.le
  have hsinv : 0 < s⁻¹ := inv_pos.2 hspos
  have hcc'' : ∀ ω e, c' ω e = s⁻¹ * c ω e := fun ω e => by rw [hcc', div_eq_inv_mul]
  have hA : ∀ n ω, triadicA c' hc' n ω = s⁻¹ • triadicA c hc n ω := fun n ω =>
    coarseA_eq_smul_of_eq_mul _ _ _ _ _ _ hsinv (hcc'' ω)
  have hB : ∀ n ω, triadicB c' hc' n ω = s • triadicB c hc n ω := fun n ω => by
    have := coarseB_eq_smul_of_eq_mul (c ω) (c' ω) 0 (3 ^ n) (fun e _ => hc ω e)
      (fun e _ => hc' ω e) hsinv (hcc'' ω)
    rwa [inv_inv] at this
  have hi : 0 < d := hd
  have hak : ∀ k, a' k = a k / s := fun k => by
    have h1 := (hab' k ⟨0, hi⟩ ⟨0, hi⟩).1
    have h2 := (hab k ⟨0, hi⟩ ⟨0, hi⟩).1
    simp only [hA, Matrix.smul_apply, smul_eq_mul, integral_const_mul, h2, Matrix.one_apply_eq,
      mul_one] at h1
    rw [div_eq_inv_mul]
    linarith
  have hbk : ∀ k, b' k = s * b k := fun k => by
    have h1 := (hab' k ⟨0, hi⟩ ⟨0, hi⟩).2
    have h2 := (hab k ⟨0, hi⟩ ⟨0, hi⟩).2
    simp only [hB, Matrix.smul_apply, smul_eq_mul, integral_const_mul, h2, Matrix.one_apply_eq,
      mul_one] at h1
    linarith
  have hprod : ∀ k, 1 ≤ a k * b k := fun k => by
    have h1 : (b k)⁻¹ ≤ a k := by linarith [(hbd k).2.2.2.2.1]
    have h2 := mul_le_mul_of_nonneg_right h1 (hbn k).le
    rwa [inv_mul_cancel₀ (hbn k).ne'] at h2
  have hpos : 0 < a' n₀ := by rw [hak]; exact div_pos (han n₀) hspos
  have heq : a' n₀ = b' n₀ := by
    rw [hak, hbk, div_eq_iff hspos.ne']
    have h3 : s * s = a n₀ / b n₀ := by rw [← hs2]; ring
    have h4 : s * s * b n₀ = a n₀ := by rw [h3]; field_simp [(hbn n₀).ne']
    linarith
  have hsq : a' n₀ ^ 2 = a n₀ * b n₀ := by
    have h3 : a' n₀ * b' n₀ = a n₀ * b n₀ := by
      rw [hak, hbk]; field_simp [hspos.ne']
    rw [pow_two]
    nth_rewrite 2 [heq]
    exact h3
  refine ⟨fun k => ⟨hak k, hbk k⟩, heq, hsq, hpos, fun k hk => ?_⟩
  have hak' : a' k ≤ a' n₀ := by
    rw [hak, hak]; exact div_le_div_of_nonneg_right (hant hk) hspos.le
  have hbk' : b' k ≤ b' n₀ := by
    rw [hbk, hbk]; exact mul_le_mul_of_nonneg_left (hantb hk) hspos.le
  have hbp : 0 < b' k := by rw [hbk]; exact mul_pos hspos (hbn k)
  have hap : 0 < a' k := by rw [hak]; exact div_pos (han k) hspos
  have hkk : 1 ≤ a' k * b' k := by
    rw [hak, hbk]
    have : a k / s * (s * b k) = a k * b k := by field_simp [hspos.ne']
    rw [this]; exact hprod k
  rw [← heq] at hbk'
  refine ⟨?_, hak', ?_, hbk'⟩
  · rw [inv_le_iff_one_le_mul₀ hpos]
    nlinarith
  · rw [inv_le_iff_one_le_mul₀ hpos]
    nlinarith

end LatticeHC

end
