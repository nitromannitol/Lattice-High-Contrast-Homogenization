import LatticeHC.Model.Continuum
import LatticeHC.Model.Lattice
import LatticeHC.Support.TwoScale.OpenBox

/-!
# Riemann sums on the unit cube

For `g` Lipschitz with constant `Lg` and bounded by `B`, the normalized sum of `g(x/L)` over
`openBox d L` is within `(d Lg + d B)/L` of `∫_Q g`: compare
with `g` on the half-open cells of side `1/L`, the cells with a zero index carrying no lattice
point.
-/

open MeasureTheory LatticeProb

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- The half-open lattice cell `Π_i [k_i / L, (k_i + 1) / L)` of side `1 / L` in `ℝ^d`. -/
def latticeCell (L : ℕ) (k : Fin d → ℤ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun i => Set.Ico ((k i : ℝ) / L) (((k i : ℝ) + 1) / L)

/-- A point lies in the cell of index `k` iff `⌊L y_i⌋ = k_i` for every coordinate. -/
theorem mem_latticeCell_iff {L : ℕ} (hL : 1 ≤ L) (k : Fin d → ℤ) (y : Fin d → ℝ) :
    y ∈ latticeCell L k ↔ ∀ i, ⌊(L : ℝ) * y i⌋ = k i := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  simp only [latticeCell, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ico]
  refine forall_congr' fun i => ?_
  rw [Int.floor_eq_iff, div_le_iff₀ hL', lt_div_iff₀ hL']
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> linarith
  · rintro ⟨h1, h2⟩; constructor <;> linarith

/-- Lattice cells are measurable. -/
theorem measurableSet_latticeCell (L : ℕ) (k : Fin d → ℤ) : MeasurableSet (latticeCell L k) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

/-- Lattice cells have volume `L^{-d}`. -/
theorem volume_latticeCell {L : ℕ} (hL : 1 ≤ L) (k : Fin d → ℤ) :
    volume (latticeCell L k) = ENNReal.ofReal (((L : ℝ) ^ d)⁻¹) := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  rw [latticeCell, Real.volume_pi_Ico, ← ENNReal.ofReal_prod_of_nonneg]
  · congr 1
    have : ∀ i : Fin d, (((k i : ℝ) + 1) / L - (k i : ℝ) / L) = (L : ℝ)⁻¹ := fun i => by
      field_simp; ring
    simp [this]
  · intro i _
    have : (((k i : ℝ) + 1) / L - (k i : ℝ) / L) = (L : ℝ)⁻¹ := by field_simp; ring
    rw [this]; positivity

/-- Lattice cells with different indices are disjoint. -/
theorem pairwise_disjoint_latticeCell {L : ℕ} (hL : 1 ≤ L) :
    Pairwise (Function.onFun Disjoint (latticeCell (d := d) L)) := by
  intro k k' hkk'
  rw [Function.onFun, Set.disjoint_left]
  intro y hy hy'
  rw [mem_latticeCell_iff hL] at hy hy'
  exact hkk' (funext fun i => (hy i).symm.trans (hy' i))

/-- The cells indexed by `{0, …, L - 1}^d` tile the half-open unit cube. -/
theorem iUnion_latticeCell {L : ℕ} (hL : 1 ≤ L) :
    (⋃ k ∈ Fintype.piFinset fun _ : Fin d => Finset.Ico (0 : ℤ) L, latticeCell L k) =
      Set.univ.pi fun _ => Set.Ico (0 : ℝ) 1 := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  ext y
  simp only [Set.mem_iUnion, Fintype.mem_piFinset, Finset.mem_Ico, exists_prop, Set.mem_pi,
    Set.mem_univ, true_implies, Set.mem_Ico, mem_latticeCell_iff hL]
  constructor
  · rintro ⟨k, hk, hy⟩ i
    have h0 := (hk i).1
    have h1 := (hk i).2
    rw [← hy i] at h0 h1
    have h2 : 0 ≤ (L : ℝ) * y i := by exact_mod_cast Int.floor_nonneg.1 h0
    have h3 : (L : ℝ) * y i < L := by exact_mod_cast Int.floor_lt.1 h1
    constructor
    · exact nonneg_of_mul_nonneg_right h2 hL'
    · nlinarith
  · intro hy
    refine ⟨fun i => ⌊(L : ℝ) * y i⌋, fun i => ⟨?_, ?_⟩, fun i => rfl⟩
    · exact Int.floor_nonneg.2 (mul_nonneg hL'.le (hy i).1)
    · refine Int.floor_lt.2 ?_
      have := (hy i).2
      push_cast
      nlinarith

/-- Two points of one lattice cell are at Euclidean distance at most `d / L`. -/
theorem dist_toLp_le_of_mem_latticeCell {L : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L) {k : Fin d → ℤ}
    {y z : Fin d → ℝ} (hy : y ∈ latticeCell L k) (hz : z ∈ latticeCell L k) :
    dist (WithLp.toLp 2 y) (WithLp.toLp 2 z) ≤ d / L := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hcoord : ∀ i, dist (y i) (z i) ≤ 1 / (L : ℝ) := fun i => by
    have hy' := hy i (Set.mem_univ i)
    have hz' := hz i (Set.mem_univ i)
    simp only [Set.mem_Ico, div_le_iff₀ hL', lt_div_iff₀ hL'] at hy' hz'
    obtain ⟨h1, h2⟩ := hy'
    obtain ⟨h3, h4⟩ := hz'
    have a1 : y i - z i ≤ 1 / (L : ℝ) := by rw [le_div_iff₀ hL']; nlinarith
    have a2 : z i - y i ≤ 1 / (L : ℝ) := by rw [le_div_iff₀ hL']; nlinarith
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith
  rw [EuclideanSpace.dist_eq, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  calc ∑ i, dist ((WithLp.toLp 2 y).ofLp i) ((WithLp.toLp 2 z).ofLp i) ^ 2
      ≤ ∑ _i : Fin d, (1 / (L : ℝ)) ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ dist_nonneg (hcoord i) 2
    _ = d * (1 / (L : ℝ)) ^ 2 := by simp
    _ ≤ (d / L) ^ 2 := by
        have h : ((d : ℝ) / L) ^ 2 = (d : ℝ) ^ 2 * (1 / (L : ℝ)) ^ 2 := by ring
        rw [h]
        exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)

/-- The integral over the open unit cube of `ℝ^d` is the integral over the open unit cube of
`Fin d → ℝ`. -/
theorem setIntegral_unitCube_eq_setIntegral_pi (g : Euc d → ℝ) :
    ∫ z in unitCube d, g z =
      ∫ y in Set.univ.pi (fun _ : Fin d => Set.Ioo (0 : ℝ) 1), g (WithLp.toLp 2 y) := by
  have h := (PiLp.volume_preserving_toLp (Fin d)).setIntegral_preimage_emb
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding g (unitCube d)
  have hpre : (WithLp.toLp 2 : (Fin d → ℝ) → Euc d) ⁻¹' unitCube d =
      Set.univ.pi (fun _ : Fin d => Set.Ioo (0 : ℝ) 1) := by
    ext y
    simp [unitCube]
  rw [← h, hpre]

/-- The index set `{0, …, L - 1}^d` of the lattice cells has `L^d` elements. -/
theorem card_latticeCellIndex (L : ℕ) :
    (Fintype.piFinset fun _ : Fin d => Finset.Ico (0 : ℤ) L).card = L ^ d := by
  rw [Fintype.card_piFinset]
  simp only [Int.card_Ico, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1

/-- The open box is contained in the index set `{0, …, L - 1}^d` of the lattice cells. -/
theorem openBox_subset_latticeCellIndex (L : ℕ) :
    openBox d L ⊆ Fintype.piFinset fun _ : Fin d => Finset.Ico (0 : ℤ) L := by
  intro x hx
  simp only [openBox, Fintype.mem_piFinset, Finset.mem_Ioo, Finset.mem_Ico] at hx ⊢
  exact fun i => ⟨(hx i).1.le, (hx i).2⟩

/-- The lattice cells with a zero coordinate index number at most `d L^{d-1}`, i.e. at most a
proportion `d / L` of all `L^d` cells. -/
theorem card_latticeCellIndex_sdiff_openBox_le {L : ℕ} (hL : 1 ≤ L) :
    ((((Fintype.piFinset fun _ : Fin d => Finset.Ico (0 : ℤ) L) \ openBox d L).card : ℕ) : ℝ) *
      ((L : ℝ) ^ d)⁻¹ ≤ d / L := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  rw [Finset.card_sdiff_of_subset (openBox_subset_latticeCellIndex L), card_latticeCellIndex,
    card_openBox_eq_pred_pow, Nat.cast_sub (Nat.pow_le_pow_left (Nat.sub_le L 1) d)]
  have hb := one_add_mul_le_pow (a := -(1 / (L : ℝ))) (by
    have : 1 / (L : ℝ) ≤ 1 := by
      rw [div_le_one hL']; exact_mod_cast hL
    linarith) d
  have h1 : (1 : ℝ) + -(1 / (L : ℝ)) = ((L - 1 : ℕ) : ℝ) / L := by
    rw [Nat.cast_sub hL]; field_simp; push_cast; ring
  rw [h1, div_pow] at hb
  have hLd : (0 : ℝ) < (L : ℝ) ^ d := by positivity
  rw [le_div_iff₀ hLd] at hb
  push_cast
  rw [← div_eq_mul_inv, div_le_iff₀ hLd]
  have h2 : (d : ℝ) / L * (L : ℝ) ^ d = d * (1 / (L : ℝ)) * (L : ℝ) ^ d := by ring
  rw [h2]
  nlinarith

/-- The real-valued volume of a lattice cell is `L^{-d}`. -/
theorem measureReal_latticeCell {L : ℕ} (hL : 1 ≤ L) (k : Fin d → ℤ) :
    volume.real (latticeCell L k) = ((L : ℝ) ^ d)⁻¹ := by
  rw [Measure.real, volume_latticeCell hL, ENNReal.toReal_ofReal (by positivity)]

/-- The volume of a lattice cell is finite. -/
theorem volume_latticeCell_lt_top {L : ℕ} (hL : 1 ≤ L) (k : Fin d → ℤ) :
    volume (latticeCell L k) < ⊤ := by
  rw [volume_latticeCell hL]; exact ENNReal.ofReal_lt_top

/-- Comparison of a Lipschitz function with its value at a point `p` of a lattice cell:
`|L^{-d} G(p) − ∫_cell G| ≤ L^{-d} · Lg · d / L`. -/
theorem abs_cell_value_sub_setIntegral_le {L : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L) (g : Euc d → ℝ)
    (Lg : ℝ) (hLg : 0 ≤ Lg) (hLip : ∀ y z, |g y - g z| ≤ Lg * dist y z) {k : Fin d → ℤ}
    {p : Fin d → ℝ}
    (hp : p ∈ latticeCell L k)
    (hint : IntegrableOn (fun y : Fin d → ℝ => g (WithLp.toLp 2 y)) (latticeCell L k)) :
    |((L : ℝ) ^ d)⁻¹ * g (WithLp.toLp 2 p) - ∫ y in latticeCell L k, g (WithLp.toLp 2 y)| ≤
      ((L : ℝ) ^ d)⁻¹ * (Lg * (d / L)) := by
  have h1 : ((L : ℝ) ^ d)⁻¹ * g (WithLp.toLp 2 p) - ∫ y in latticeCell L k, g (WithLp.toLp 2 y) =
      ∫ y in latticeCell L k, (g (WithLp.toLp 2 p) - g (WithLp.toLp 2 y)) := by
    have hc : IntegrableOn (fun _ : Fin d → ℝ => g (WithLp.toLp 2 p)) (latticeCell L k) :=
      integrableOn_const (volume_latticeCell_lt_top hL k).ne enorm_ne_top
    rw [integral_sub hc hint, setIntegral_const, measureReal_latticeCell hL, smul_eq_mul]
  rw [h1, ← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (volume_latticeCell_lt_top hL k)
    (C := Lg * (d / L)) fun y hy => ?_).trans_eq ?_
  · rw [Real.norm_eq_abs]
    exact (hLip _ _).trans (mul_le_mul_of_nonneg_left
      (dist_toLp_le_of_mem_latticeCell hd hL hp hy) hLg)
  · rw [measureReal_latticeCell hL]; ring

/-- **Riemann sums on the unit cube**: for `g`
Lipschitz with constant `Lg` and bounded by `B`, the average of `g(x/L)` over the interior lattice
points `x ∈ {1, …, L − 1}^d`, normalized by `L^{−d}`, is within `(d Lg + d B)/L` of `∫_Q g`: compare
`g(x/L)` with `g` on the cell `x/L + [0, 1/L)^d` (diameter `√d/L`), and the at most `d L^{d−1}`
cells of `[0, 1)^d` with a zero coordinate index carry no lattice point. -/
theorem abs_riemann_sum_sub_integral_le (hd : 1 ≤ d) (L : ℕ) (hL : 1 ≤ L) (g : Euc d → ℝ)
    (Lg B : ℝ) (hLip : ∀ y z, |g y - g z| ≤ Lg * dist y z) (hB : ∀ z, |g z| ≤ B) :
    |((L : ℝ) ^ d)⁻¹ * ∑ x ∈ openBox d L, g ((L : ℝ)⁻¹ • toEuc x) -
        ∫ z in unitCube d, g z| ≤ (d * Lg + d * B) / L := by
  classical
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hLd : (0 : ℝ) < (L : ℝ) ^ d := by positivity
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hLg : 0 ≤ Lg := by
    have h := hLip 0 (EuclideanSpace.single ⟨0, hd⟩ 1)
    have h2 : dist (0 : Euc d) (EuclideanSpace.single ⟨0, hd⟩ 1) = 1 := by simp
    rw [h2, mul_one] at h
    exact (abs_nonneg _).trans h
  have hgc : Continuous g := by
    refine (LipschitzWith.of_dist_le_mul (K := Lg.toNNReal) fun y z => ?_).continuous
    rw [Real.dist_eq, Real.coe_toNNReal _ hLg]
    exact hLip y z
  have hint : ∀ k, IntegrableOn (fun y : Fin d → ℝ => g (WithLp.toLp 2 y)) (latticeCell L k) :=
    fun k => Measure.integrableOn_of_bounded (volume_latticeCell_lt_top hL k).ne
      ((hgc.comp (PiLp.continuous_toLp 2 _)).aestronglyMeasurable) (M := B)
      (Filter.Eventually.of_forall fun y => by simpa using hB (WithLp.toLp 2 y))
  set K : Finset (Fin d → ℤ) := Fintype.piFinset fun _ : Fin d => Finset.Ico (0 : ℤ) L with hK
  have hI : ∫ z in unitCube d, g z = ∑ k ∈ K, ∫ y in latticeCell L k, g (WithLp.toLp 2 y) := by
    rw [setIntegral_unitCube_eq_setIntegral_pi]
    have hae : (Set.univ.pi fun _ : Fin d => Set.Ioo (0 : ℝ) 1) =ᵐ[volume]
        (Set.univ.pi fun _ : Fin d => Set.Ico (0 : ℝ) 1) := by
      rw [volume_pi]
      exact Measure.ae_eq_set_pi fun _ _ => Ioo_ae_eq_Ico
    rw [setIntegral_congr_set hae, ← iUnion_latticeCell hL]
    exact integral_biUnion_finset K (fun k _ => measurableSet_latticeCell L k)
      (fun k _ k' _ hkk' => pairwise_disjoint_latticeCell hL hkk') (fun k _ => hint k)
  have hpt : ∀ x : Fin d → ℤ,
      (L : ℝ)⁻¹ • toEuc x = WithLp.toLp 2 (fun i => (x i : ℝ) / L) := by
    intro x; ext i; simp [toEuc, div_eq_inv_mul]
  have hmem : ∀ x : Fin d → ℤ, (fun i => (x i : ℝ) / L) ∈ latticeCell L x := by
    intro x i _
    refine ⟨le_rfl, ?_⟩
    show (x i : ℝ) / L < ((x i : ℝ) + 1) / L
    gcongr; linarith
  rw [hI]
  simp_rw [hpt]
  have hsum : ((L : ℝ) ^ d)⁻¹ * ∑ x ∈ openBox d L, g (WithLp.toLp 2 fun i => (x i : ℝ) / L) -
      ∑ k ∈ K, ∫ y in latticeCell L k, g (WithLp.toLp 2 y) =
      ∑ x ∈ openBox d L, (((L : ℝ) ^ d)⁻¹ * g (WithLp.toLp 2 fun i => (x i : ℝ) / L) -
        ∫ y in latticeCell L x, g (WithLp.toLp 2 y)) -
      ∑ k ∈ K \ openBox d L, ∫ y in latticeCell L k, g (WithLp.toLp 2 y) := by
    rw [← Finset.sum_sdiff (openBox_subset_latticeCellIndex L)
      (f := fun k => ∫ y in latticeCell L k, g (WithLp.toLp 2 y)),
      Finset.sum_sub_distrib, Finset.mul_sum]
    ring
  rw [hsum]
  have hA : |∑ x ∈ openBox d L, (((L : ℝ) ^ d)⁻¹ * g (WithLp.toLp 2 fun i => (x i : ℝ) / L) -
        ∫ y in latticeCell L x, g (WithLp.toLp 2 y))| ≤ d * Lg / L := by
    calc _ ≤ ∑ x ∈ openBox d L, |(((L : ℝ) ^ d)⁻¹ *
            g (WithLp.toLp 2 fun i => (x i : ℝ) / L) -
          ∫ y in latticeCell L x, g (WithLp.toLp 2 y))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x ∈ openBox d L, (((L : ℝ) ^ d)⁻¹ * (Lg * (d / L))) :=
          Finset.sum_le_sum fun x _ =>
            abs_cell_value_sub_setIntegral_le hd hL g Lg hLg hLip (hmem x) (hint x)
      _ = ((L - 1 : ℕ) ^ d : ℕ) * (((L : ℝ) ^ d)⁻¹ * (Lg * (d / L))) := by
          rw [Finset.sum_const, card_openBox_eq_pred_pow, nsmul_eq_mul]
      _ ≤ (L : ℝ) ^ d * (((L : ℝ) ^ d)⁻¹ * (Lg * (d / L))) := by
          have hc : (((L - 1 : ℕ) ^ d : ℕ) : ℝ) ≤ (L : ℝ) ^ d := by
            exact_mod_cast Nat.pow_le_pow_left (Nat.sub_le L 1) d
          exact mul_le_mul_of_nonneg_right hc (by positivity)
      _ = d * Lg / L := by field_simp
  have hC : |∑ k ∈ K \ openBox d L, ∫ y in latticeCell L k, g (WithLp.toLp 2 y)| ≤
      d * B / L := by
    calc _ ≤ ∑ k ∈ K \ openBox d L, |∫ y in latticeCell L k, g (WithLp.toLp 2 y)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ K \ openBox d L, (B * ((L : ℝ) ^ d)⁻¹) := Finset.sum_le_sum fun k _ => by
          rw [← Real.norm_eq_abs]
          have h := norm_setIntegral_le_of_norm_le_const (volume_latticeCell_lt_top hL k)
            (f := fun y : Fin d → ℝ => g (WithLp.toLp 2 y)) (C := B)
            (fun y _ => by simpa using hB _)
          rwa [measureReal_latticeCell hL] at h
      _ = ((K \ openBox d L).card : ℝ) * (B * ((L : ℝ) ^ d)⁻¹) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = B * (((K \ openBox d L).card : ℝ) * ((L : ℝ) ^ d)⁻¹) := by ring
      _ ≤ B * (d / L) :=
          mul_le_mul_of_nonneg_left (card_latticeCellIndex_sdiff_openBox_le hL) hB0
      _ = d * B / L := by ring
  calc _ ≤ |∑ x ∈ openBox d L, (((L : ℝ) ^ d)⁻¹ * g (WithLp.toLp 2 fun i => (x i : ℝ) / L) -
        ∫ y in latticeCell L x, g (WithLp.toLp 2 y))| +
      |∑ k ∈ K \ openBox d L, ∫ y in latticeCell L k, g (WithLp.toLp 2 y)| := abs_sub _ _
    _ ≤ d * Lg / L + d * B / L := add_le_add hA hC
    _ = _ := by ring

end LatticeHC

end
