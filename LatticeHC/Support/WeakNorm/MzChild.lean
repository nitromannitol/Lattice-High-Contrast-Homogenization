import LatticeHC.Support.AppendixA.BlockAverageVariance
import LatticeHC.Support.AppendixA.CoarseLaw
import LatticeHC.Support.WeakNorm.MzMoment

/-!
# Concentration of child averages in L^{2m}

The estimate (e:FR-conc): for a stationary law
of range `R < 3^ℓ` and a measurable centred function `φ` of the coarse matrices with `φ(X_{□_ℓ}) ∈
L^{2m}`, the average of `φ(X_Q)` over the children of scale `ℓ` of `□_k` has `2m`-th moment at most
`C 3^{−md(k−ℓ)} E φ(X_{□_ℓ})^{2m}`: the parity classes of children are independent families, and the
Marcinkiewicz–Zygmund inequality applies to each.
-/

open LatticeProb Matrix Finset MeasureTheory ProbabilityTheory

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- **Transfer of `L^p` membership between cubes.** Membership in `L^p` of a measurable function
of the pair `(A_{z+□}, B_{z+□})` does not depend on `z`. -/
theorem memLp_coarsePair_shift {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Ω → Edge d → ℝ} (hc : ∀ ω e, 0 < c ω e) (hcm : ∀ e, Measurable fun ω => c ω e)
    (hst : IsEdgeShiftStationary (μ.map c)) (z : Site d) (L : ℕ) {p : ENNReal}
    {ψ : (Fin d → Fin d → ℝ) × (Fin d → Fin d → ℝ) → ℝ} (hψ : Measurable ψ)
    (h : MemLp (fun ω => ψ (coarsePair (c ω) (hc ω) 0 L)) p μ) :
    MemLp (fun ω => ψ (coarsePair (c ω) (hc ω) z L)) p μ := by
  have hmap := map_coarsePair_shift hc hcm hst z L
  have h1 := (measurable_coarsePair hcm hc z L).aemeasurable (μ := μ)
  have h0 := (measurable_coarsePair hcm hc 0 L).aemeasurable (μ := μ)
  have h' := (memLp_map_measure_iff (p := p) (hψ.aestronglyMeasurable) h0).2 h
  rw [← hmap] at h'
  exact (memLp_map_measure_iff (hψ.aestronglyMeasurable) h1).1 h'

/-- The edges of the cubes `z a + {0,…,L}^d`, `a ∈ Fin n`, are pairwise far apart at every range
`R < L` if distinct cubes are separated by a gap of at least `2L` in some coordinate. -/
theorem pairwiseFar_edgesOf_of_gap {R : ℝ} {L : ℕ} (hL : R < L) {n : ℕ} {z : Fin n → Site d}
    (hgap : ∀ a b, a ≠ b → ∃ i, z a i + 2 * L ≤ z b i ∨ z b i + 2 * L ≤ z a i) :
    PairwiseFar R fun a : Fin n => (↑(edgesOf (z a) L) : Set (Edge d)) := by
  have hmem : ∀ {w : Site d} {e : Edge d} {x : Site d}, e ∈ edgesOf w L →
      x ∈ ({e.src, e.tgt} : Set (Site d)) → x ∈ latticeCube w L := by
    intro w e x he hx
    simp only [edgesOf, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at he
    rcases hx with rfl | rfl
    · exact he.1
    · exact he.2
  intro a b hab e he e' he' x hx x' hx'
  obtain ⟨i, hi | hi⟩ := hgap a b hab
  · exact lt_of_lt_of_le hL (le_supDist_of_mem_latticeCube (hmem he hx) (hmem he' hx') i hi).1
  · exact lt_of_lt_of_le hL (le_supDist_of_mem_latticeCube (hmem he' hx') (hmem he hx) i hi).2

/-- **Independence of the cubes of a gapped family under a finite range.** If the corners
`z a`, `a ∈ ι`, of the cubes `z a + {0,…,L}^d` of side `L > R` are pairwise separated by a gap of at
least `2L` in some coordinate, then any measurable function `φ` of the pair of coarse-grained
matrices gives an independent family `φ(A_{z a+□}, B_{z a+□})`. -/
theorem iIndepFun_coarsePair_of_gap {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {c : Ω → Edge d → ℝ} (hc : ∀ ω e, 0 < c ω e) {R : ℝ}
    (hfr : FiniteRange R μ c) {L : ℕ} (hL : R < L) {ι : Type} [Fintype ι] {z : ι → Site d}
    (hgap : ∀ a b, a ≠ b → ∃ i, z a i + 2 * L ≤ z b i ∨ z b i + 2 * L ≤ z a i)
    {φ : (Fin d → Fin d → ℝ) × (Fin d → Fin d → ℝ) → ℝ} (hφ : Measurable φ) :
    iIndepFun (fun a ω => φ (coarsePair (c ω) (hc ω) (z a) L)) μ := by
  set e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι with he
  have hgap' : ∀ a b : Fin (Fintype.card ι), a ≠ b →
      ∃ i, (z (e.symm a)) i + 2 * L ≤ (z (e.symm b)) i ∨
        (z (e.symm b)) i + 2 * L ≤ (z (e.symm a)) i :=
    fun a b hab => hgap _ _ (e.symm.injective.ne hab)
  have h := iIndepFun_coarse_of_far hc hfr (fun a => z (e.symm a)) L
    (pairwiseFar_edgesOf_of_gap hL hgap')
  have h' := h.precomp e.injective
  have hg : Measurable fun M : Fin d → Fin d → ℝ × ℝ =>
      φ ((fun i j => (M i j).1, fun i j => (M i j).2) :
        (Fin d → Fin d → ℝ) × (Fin d → Fin d → ℝ)) := by
    refine hφ.comp (Measurable.prodMk ?_ ?_)
    · exact measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j =>
        measurable_fst.comp ((measurable_pi_apply j).comp (measurable_pi_apply i))
    · exact measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j =>
        measurable_snd.comp ((measurable_pi_apply j).comp (measurable_pi_apply i))
  have h'' := h'.comp (fun _ => fun M : Fin d → Fin d → ℝ × ℝ =>
    φ ((fun i j => (M i j).1, fun i j => (M i j).2) :
        (Fin d → Fin d → ℝ) × (Fin d → Fin d → ℝ))) fun _ => hg
  refine h''.congr fun a => Filter.Eventually.of_forall fun ω => ?_
  simp [Function.comp, coarsePair]

/-- A real function in `L^{2m}` has an integrable `2m`-th power. -/
theorem integrable_pow_two_mul_of_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m : ℕ} (hm : 1 ≤ m) {f : Ω → ℝ} (h : MemLp f (2 * m) μ) :
    Integrable (fun ω => f ω ^ (2 * m)) μ := by
  have h' : MemLp f ((2 * m : ℕ) : ENNReal) μ := by simpa using h
  refine (h'.integrable_norm_pow (by omega)).congr (Filter.Eventually.of_forall fun ω => ?_)
  simp only [Real.norm_eq_abs]
  exact (even_two_mul m).pow_abs _

/-- **Moment of the sum over a gapped set of children.** For a set `S` of children indices any
two of which differ by at least `2` in some coordinate, `E(Σ_{y∈S} φ(X_{Q_y}))^{2m} ≤ C_m |S|^m K`
with `K = E φ(X_{□_ℓ})^{2m}`: the summands are independent, centred, and identically distributed
(`exists_integral_sum_pow_le`). -/
theorem exists_child_class_moment_le (m : ℕ) (hm : 1 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {c : Ω → Edge d → ℝ} (hc : ∀ ω e, 0 < c ω e), (∀ e, Measurable fun ω => c ω e) →
      ∀ {R : ℝ}, IsEdgeShiftStationary (μ.map c) → FiniteRange R μ c →
      ∀ {ℓ : ℕ}, R < (3 : ℝ) ^ ℓ →
      ∀ {φ : (Fin d → Fin d → ℝ) × (Fin d → Fin d → ℝ) → ℝ}, Measurable φ →
      MemLp (fun ω => φ (coarsePair (c ω) (hc ω) 0 (3 ^ ℓ))) (2 * m) μ →
      ∫ ω, φ (coarsePair (c ω) (hc ω) 0 (3 ^ ℓ)) ∂μ = 0 →
      ∀ S : Finset (Fin d → ℕ),
      (∀ y ∈ S, ∀ y' ∈ S, y ≠ y' → ∃ i, y i + 2 ≤ y' i ∨ y' i + 2 ≤ y i) →
      MemLp (fun ω => ∑ y ∈ S, φ (coarsePair (c ω) (hc ω) (fun i => (3 ^ ℓ * y i : ℤ)) (3 ^ ℓ)))
          (2 * m) μ ∧
        ∫ ω, (∑ y ∈ S, φ (coarsePair (c ω) (hc ω) (fun i => (3 ^ ℓ * y i : ℤ)) (3 ^ ℓ))) ^ (2 * m)
            ∂μ ≤
          C * (S.card : ℝ) ^ m * ∫ ω, φ (coarsePair (c ω) (hc ω) 0 (3 ^ ℓ)) ^ (2 * m) ∂μ := by
  obtain ⟨C, hC0, hC⟩ := exists_integral_sum_pow_le.{u_1} m hm
  refine ⟨C, hC0, ?_⟩
  intro Ω _ μ _ c hc hcm R hst hfr ℓ hR φ hφ hmem hmean S hS
  set zc : (Fin d → ℕ) → Site d := fun y i => (3 ^ ℓ * y i : ℤ) with hzc
  set X : S → Ω → ℝ := fun y ω => φ (coarsePair (c ω) (hc ω) (zc y.1) (3 ^ ℓ)) with hX
  have hL : R < ((3 ^ ℓ : ℕ) : ℝ) := by simpa using hR
  have hXmem : ∀ y : S, MemLp (X y) (2 * m) μ := fun y =>
    memLp_coarsePair_shift hc hcm hst (zc y.1) (3 ^ ℓ) hφ hmem
  refine ⟨memLp_finsetSum S fun y _ => memLp_coarsePair_shift hc hcm hst (zc y) (3 ^ ℓ) hφ hmem,
    ?_⟩
  have hgap : ∀ a b : S, a ≠ b → ∃ i, (zc a.1) i + 2 * ((3 ^ ℓ : ℕ) : ℤ) ≤ (zc b.1) i ∨
      (zc b.1) i + 2 * ((3 ^ ℓ : ℕ) : ℤ) ≤ (zc a.1) i := by
    intro a b hab
    obtain ⟨i, hi | hi⟩ := hS a.1 a.2 b.1 b.2 (Subtype.coe_injective.ne hab)
    · refine ⟨i, Or.inl ?_⟩
      have h' : (a.1 i : ℤ) + 2 ≤ b.1 i := by exact_mod_cast hi
      have h3 : (0 : ℤ) ≤ 3 ^ ℓ := by positivity
      simp only [hzc]
      push_cast
      nlinarith
    · refine ⟨i, Or.inr ?_⟩
      have h' : (b.1 i : ℤ) + 2 ≤ a.1 i := by exact_mod_cast hi
      have h3 : (0 : ℤ) ≤ 3 ^ ℓ := by positivity
      simp only [hzc]
      push_cast
      nlinarith
  have hind : iIndepFun X μ :=
    iIndepFun_coarsePair_of_gap hc hfr hL (z := fun y : S => zc y.1) hgap hφ
  have hXmeas : ∀ y : S, Measurable (X y) := fun y =>
    hφ.comp (measurable_coarsePair hcm hc (zc y.1) (3 ^ ℓ))
  have hXmean : ∀ y : S, ∫ ω, X y ω ∂μ = 0 := fun y => by
    rw [hX]
    simp only
    rw [(integral_memLp_coarsePair_shift hc hcm hst (zc y.1) (3 ^ ℓ) hφ).1, hmean]
  have hXK : ∀ y : S, ∫ ω, X y ω ^ (2 * m) ∂μ =
      ∫ ω, φ (coarsePair (c ω) (hc ω) 0 (3 ^ ℓ)) ^ (2 * m) ∂μ := fun y =>
    (integral_memLp_coarsePair_shift hc hcm hst (zc y.1) (3 ^ ℓ) (hφ.pow_const (2 * m))).1
  have h := hC μ X hXmeas hind hXmean
    (∫ ω, φ (coarsePair (c ω) (hc ω) 0 (3 ^ ℓ)) ^ (2 * m) ∂μ)
    fun y => ⟨integrable_pow_two_mul_of_memLp hm (hXmem y), (hXK y).le⟩
  have hsum : ∀ ω, ∑ y : S, X y ω = ∑ y ∈ S, φ (coarsePair (c ω) (hc ω) (zc y) (3 ^ ℓ)) :=
    fun ω => Finset.sum_coe_sort S fun y => φ (coarsePair (c ω) (hc ω) (zc y) (3 ^ ℓ))
  simp only [hsum, Fintype.card_coe] at h
  exact h

/-- **Jensen's inequality for even powers of a finite sum**: for `m ≥ 1`,
`(Σ_{i∈s} f i)^{2m} ≤ |s|^{2m-1} Σ_{i∈s} (f i)^{2m}`. -/
theorem pow_two_mul_sum_le_card_pow_mul_sum {ι : Type*} {m : ℕ} (hm : 1 ≤ m) (s : Finset ι)
    (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ (2 * m) ≤ (s.card : ℝ) ^ (2 * m - 1) * ∑ i ∈ s, f i ^ (2 * m) := by
  obtain ⟨n, hn⟩ : ∃ n, 2 * m = n + 1 := ⟨2 * m - 1, by omega⟩
  have hn' : 2 * m - 1 = n := by omega
  have hev : Even (2 * m) := even_two_mul m
  have h := pow_sum_le_card_mul_sum_pow (s := s) (f := fun i => |f i|)
    (fun i _ => abs_nonneg _) n
  rw [hn', hn]
  calc (∑ i ∈ s, f i) ^ (n + 1) = |∑ i ∈ s, f i| ^ (n + 1) := by
        rw [← hn]
        exact (hev.pow_abs _).symm
    _ ≤ (∑ i ∈ s, |f i|) ^ (n + 1) :=
        pow_le_pow_left₀ (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) _
    _ ≤ _ := h.trans (le_of_eq (by
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← hn]
        exact hev.pow_abs _))

/-- **Concentration of child averages in `L^{2m}`** ((e:FR-conc)): for a stationary law of range
`R < 3^ℓ`, a measurable `φ` of the pair of coarse matrices with `φ(X_{□_ℓ}) ∈ L^{2m}` and mean
zero, the average of `φ(X_Q)` over the `3^{d(k−ℓ)}` children `Q` of scale `ℓ` of `□_k` satisfies
`E(avg_Q φ(X_Q))^{2m} ≤ C 3^{−m d (k−ℓ)} E φ(X_{□_ℓ})^{2m}`: split the children into the `2^d`
parity classes, which are independent within a class (`iIndepFun_coarse_of_far`), and apply the
even-moment Marcinkiewicz–Zygmund inequality to each class. -/
theorem exists_child_average_moment_le (m : ℕ) (hm : 1 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {c : Ω → Edge d → ℝ} (hc : ∀ ω e, 0 < c ω e), (∀ e, Measurable fun ω => c ω e) →
      ∀ {R : ℝ}, IsEdgeShiftStationary (μ.map c) → FiniteRange R μ c →
      ∀ {ℓ k : ℕ}, R < (3 : ℝ) ^ ℓ →
      ∀ {φ : (Fin d → Fin d → ℝ) × (Fin d → Fin d → ℝ) → ℝ}, Measurable φ →
      MemLp (fun ω => φ (coarsePair (c ω) (hc ω) 0 (3 ^ ℓ))) (2 * m) μ →
      ∫ ω, φ (coarsePair (c ω) (hc ω) 0 (3 ^ ℓ)) ∂μ = 0 →
      ∫⁻ ω, ENNReal.ofReal ((((3 : ℝ) ^ (d * (k - ℓ)))⁻¹ *
          ∑ y ∈ Fintype.piFinset fun _ : Fin d => Finset.range (3 ^ (k - ℓ)),
            φ (coarsePair (c ω) (hc ω) (fun i => (3 ^ ℓ * y i : ℤ)) (3 ^ ℓ))) ^ (2 * m)) ∂μ ≤
        ENNReal.ofReal (C * (((3 : ℝ) ^ (d * (k - ℓ)))⁻¹) ^ m) *
          ∫⁻ ω, ENNReal.ofReal (φ (coarsePair (c ω) (hc ω) 0 (3 ^ ℓ)) ^ (2 * m)) ∂μ := by
  classical
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_child_class_moment_le.{u_1} (d := d) m hm
  refine ⟨(2 : ℝ) ^ (d * (2 * m)) * C₁, mul_nonneg (by positivity) hC₁0, ?_⟩
  intro Ω _ μ _ c hc hcm R hst hfr ℓ k hR φ hφ hmem hmean
  set Y : Finset (Fin d → ℕ) := Fintype.piFinset fun _ : Fin d => Finset.range (3 ^ (k - ℓ))
    with hY
  set zc : (Fin d → ℕ) → Site d := fun y i => (3 ^ ℓ * y i : ℤ) with hzc
  set X : (Fin d → ℕ) → Ω → ℝ := fun y ω => φ (coarsePair (c ω) (hc ω) (zc y) (3 ^ ℓ)) with hX
  set N : ℝ := (3 : ℝ) ^ (d * (k - ℓ)) with hN
  set K : ℝ := ∫ ω, φ (coarsePair (c ω) (hc ω) 0 (3 ^ ℓ)) ^ (2 * m) ∂μ with hK
  have hNpos : 0 < N := by positivity
  have hcard : (Y.card : ℝ) = N := by
    rw [hY, card_child_index]
    simp [hN]
  have hK0 : 0 ≤ K := integral_nonneg fun ω => (even_two_mul m).pow_nonneg _
  have hKint : Integrable (fun ω => φ (coarsePair (c ω) (hc ω) 0 (3 ^ ℓ)) ^ (2 * m)) μ :=
    integrable_pow_two_mul_of_memLp hm hmem
  set t : Finset (Fin d → ℕ) := Fintype.piFinset fun _ : Fin d => Finset.range 2 with ht
  set cls : (Fin d → ℕ) → Finset (Fin d → ℕ) :=
    fun s => Y.filter fun y => (fun i => y i % 2) = s with hcls
  have hmaps : ∀ y ∈ Y, (fun i => y i % 2) ∈ t := by
    intro y _
    rw [ht, Fintype.mem_piFinset]
    intro i
    exact Finset.mem_range.2 (Nat.mod_lt _ (by norm_num))
  have hsplit : ∀ ω, ∑ y ∈ Y, X y ω = ∑ s ∈ t, ∑ y ∈ cls s, X y ω := fun ω =>
    (Finset.sum_fiberwise_of_maps_to hmaps (fun y => X y ω)).symm
  have hgap : ∀ s, ∀ y ∈ cls s, ∀ y' ∈ cls s, y ≠ y' → ∃ i, y i + 2 ≤ y' i ∨ y' i + 2 ≤ y i := by
    intro s y hy y' hy' hne
    rw [hcls, Finset.mem_filter] at hy hy'
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    have h1 := congrFun hy.2 i
    have h2 := congrFun hy'.2 i
    exact ⟨i, by omega⟩
  have hclass : ∀ s ∈ t, MemLp (fun ω => ∑ y ∈ cls s, X y ω) (2 * m) μ ∧
      ∫ ω, (∑ y ∈ cls s, X y ω) ^ (2 * m) ∂μ ≤ C₁ * N ^ m * K := by
    intro s _
    obtain ⟨h1, h2⟩ := hC₁ hc hcm hst hfr hR hφ hmem hmean (cls s) (hgap s)
    refine ⟨h1, h2.trans ?_⟩
    have hle : ((cls s).card : ℝ) ≤ N := by
      rw [← hcard]
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    have h3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hle m
    have h4 := mul_le_mul_of_nonneg_left h3 hC₁0
    exact mul_le_mul_of_nonneg_right h4 hK0
  have hMemU : MemLp (fun ω => ∑ y ∈ Y, X y ω) (2 * m) μ :=
    memLp_finsetSum Y fun y _ => memLp_coarsePair_shift hc hcm hst (zc y) (3 ^ ℓ) hφ hmem
  have hMemAvg : MemLp (fun ω => N⁻¹ * ∑ y ∈ Y, X y ω) (2 * m) μ := hMemU.const_mul _
  have hreal : ∫ ω, (∑ y ∈ Y, X y ω) ^ (2 * m) ∂μ ≤
      ((2 : ℝ) ^ d) ^ (2 * m) * (C₁ * N ^ m * K) := by
    have hcardt : (t.card : ℝ) = 2 ^ d := by
      rw [ht, Fintype.card_piFinset]
      simp
    have hintT : ∀ s ∈ t, Integrable (fun ω => (∑ y ∈ cls s, X y ω) ^ (2 * m)) μ :=
      fun s hs => integrable_pow_two_mul_of_memLp hm (hclass s hs).1
    calc ∫ ω, (∑ y ∈ Y, X y ω) ^ (2 * m) ∂μ
        ≤ ∫ ω, (t.card : ℝ) ^ (2 * m - 1) * ∑ s ∈ t, (∑ y ∈ cls s, X y ω) ^ (2 * m) ∂μ := by
          refine integral_mono (integrable_pow_two_mul_of_memLp hm hMemU) ?_ fun ω => ?_
          · exact (integrable_finsetSum t hintT).const_mul _
          · rw [hsplit ω]
            exact pow_two_mul_sum_le_card_pow_mul_sum hm t _
      _ = (t.card : ℝ) ^ (2 * m - 1) * ∑ s ∈ t, ∫ ω, (∑ y ∈ cls s, X y ω) ^ (2 * m) ∂μ := by
          rw [integral_const_mul, integral_finsetSum t hintT]
      _ ≤ (t.card : ℝ) ^ (2 * m - 1) * ∑ s ∈ t, (C₁ * N ^ m * K) := by
          gcongr with s hs
          exact (hclass s hs).2
      _ = ((2 : ℝ) ^ d) ^ (2 * m) * (C₁ * N ^ m * K) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ← pow_succ, hcardt]
          congr 2
          omega
  have hfinal : ∫ ω, (N⁻¹ * ∑ y ∈ Y, X y ω) ^ (2 * m) ∂μ ≤
      ((2 : ℝ) ^ (d * (2 * m)) * C₁) * N⁻¹ ^ m * K := by
    have hab : N⁻¹ ^ m * N ^ m = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hNpos.ne', one_pow]
    have e1 : N⁻¹ ^ (2 * m) = N⁻¹ ^ m * N⁻¹ ^ m := by rw [two_mul, pow_add]
    have e2 : ((2 : ℝ) ^ d) ^ (2 * m) = 2 ^ (d * (2 * m)) := (pow_mul _ _ _).symm
    calc ∫ ω, (N⁻¹ * ∑ y ∈ Y, X y ω) ^ (2 * m) ∂μ
        = N⁻¹ ^ (2 * m) * ∫ ω, (∑ y ∈ Y, X y ω) ^ (2 * m) ∂μ := by
          simp_rw [mul_pow]
          rw [integral_const_mul]
      _ ≤ N⁻¹ ^ (2 * m) * (((2 : ℝ) ^ d) ^ (2 * m) * (C₁ * N ^ m * K)) :=
          mul_le_mul_of_nonneg_left hreal (by positivity)
      _ = ((2 : ℝ) ^ (d * (2 * m)) * C₁) * N⁻¹ ^ m * K * (N⁻¹ ^ m * N ^ m) := by
          rw [e1, e2]
          ring
      _ = _ := by rw [hab, mul_one]
  calc ∫⁻ ω, ENNReal.ofReal ((N⁻¹ * ∑ y ∈ Y, X y ω) ^ (2 * m)) ∂μ
      = ENNReal.ofReal (∫ ω, (N⁻¹ * ∑ y ∈ Y, X y ω) ^ (2 * m) ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal (integrable_pow_two_mul_of_memLp hm hMemAvg)
          (Filter.Eventually.of_forall fun ω => (even_two_mul m).pow_nonneg _)).symm
    _ ≤ ENNReal.ofReal (((2 : ℝ) ^ (d * (2 * m)) * C₁) * N⁻¹ ^ m * K) :=
        ENNReal.ofReal_le_ofReal hfinal
    _ = ENNReal.ofReal (((2 : ℝ) ^ (d * (2 * m)) * C₁) * N⁻¹ ^ m) * ENNReal.ofReal K :=
        ENNReal.ofReal_mul (by positivity)
    _ = _ := by
        rw [hK, ofReal_integral_eq_lintegral_ofReal hKint
          (Filter.Eventually.of_forall fun ω => (even_two_mul m).pow_nonneg _)]

end LatticeHC

end
