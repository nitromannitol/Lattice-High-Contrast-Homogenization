import LatticeHC.Support.Analysis.WeightedSobolev
import LatticeHC.Support.Lattice.Membership

/-!
# The local corrector estimate

The estimate (e:local-corrector): `avg_B m h² ≤ C ℓ² ‖m‖_{2d,B} ‖ν‖_{2d,B}
ℰ_B(h)` for `h` vanishing on the vertex boundary of a lattice cube `B` of side `ℓ`. Hölder with
exponents `2d` and `2d/(2d−1)`, the monotonicity of local norms in the exponent, and the weighted
Sobolev inequality for the zero extension of `h`, whose edge energy is the cube energy of `h`
because edges in faces carry no gradient.
-/

open LatticeProb
open scoped ENNReal

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- The local norm depends only on the values of the function on the set. -/
theorem localNorm_congr {p : ℝ} {B : Finset (Site d)} {f g : Site d → ℝ≥0∞}
    (h : ∀ x ∈ B, f x = g x) : localNorm p B f = localNorm p B g := by
  have hs : ∑ x ∈ B, f x ^ p = ∑ x ∈ B, g x ^ p :=
    Finset.sum_congr rfl fun x hx => by rw [h x hx]
  simp only [localNorm, avg, hs]

/-- **Normalized Hölder inequality** for averages over a nonempty finite set. -/
theorem avg_mul_le_localNorm_mul_localNorm {p q : ℝ} (hpq : p.HolderConjugate q)
    {B : Finset (Site d)} (hB : B.card ≠ 0) (f g : Site d → ℝ≥0∞) :
    avg B (fun x => f x * g x) ≤ localNorm p B f * localNorm q B g := by
  have hM0 : ((B.card : ℝ≥0∞))⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)
  have hMt : ((B.card : ℝ≥0∞))⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (by exact_mod_cast hB)
  have hsplit : ((B.card : ℝ≥0∞))⁻¹ =
      ((B.card : ℝ≥0∞))⁻¹ ^ (1 / p) * ((B.card : ℝ≥0∞))⁻¹ ^ (1 / q) := by
    rw [← ENNReal.rpow_add _ _ hM0 hMt, one_div, one_div, hpq.inv_add_inv_eq_one,
      ENNReal.rpow_one]
  simp only [localNorm, avg]
  calc _ ≤ ((B.card : ℝ≥0∞))⁻¹ * ((∑ x ∈ B, f x ^ p) ^ (1 / p) * (∑ x ∈ B, g x ^ q) ^ (1 / q)) :=
        mul_le_mul_right (ENNReal.inner_le_Lp_mul_Lq B f g hpq) _
    _ = _ := by
      conv_lhs => rw [hsplit]
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by simp [hpq.pos.le]),
        ENNReal.mul_rpow_of_nonneg _ _ (by simp [hpq.symm.pos.le])]
      ring

/-- The normalized local norms are nondecreasing in the exponent (Jensen). -/
theorem localNorm_le_localNorm_of_le {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    {B : Finset (Site d)} (hB : B.card ≠ 0) (f : Site d → ℝ≥0∞) :
    localNorm p B f ≤ localNorm q B f := by
  have hq : 0 < q := hp.trans_le hpq
  have hr : 1 ≤ q / p := (one_le_div hp).2 hpq
  have hw : ∑ _x ∈ B, ((B.card : ℝ≥0∞))⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, ENNReal.mul_inv_cancel]
    · exact_mod_cast hB
    · exact ENNReal.natCast_ne_top _
  have key := ENNReal.rpow_arith_mean_le_arith_mean_rpow B (fun _ => ((B.card : ℝ≥0∞))⁻¹)
    (fun x => f x ^ p) hw hr
  simp only [← Finset.mul_sum] at key
  simp only [localNorm, avg]
  calc _ = (((B.card : ℝ≥0∞)⁻¹ * ∑ x ∈ B, f x ^ p) ^ (q / p)) ^ (1 / q) := by
        rw [← ENNReal.rpow_mul]
        congr 1
        field_simp
    _ ≤ (((B.card : ℝ≥0∞)⁻¹ * ∑ x ∈ B, (f x ^ p) ^ (q / p))) ^ (1 / q) :=
        ENNReal.rpow_le_rpow key (by positivity)
    _ = _ := by
        refine congrArg (· ^ (1 / q)) (congrArg _ (Finset.sum_congr rfl fun x _ => ?_))
        rw [← ENNReal.rpow_mul]
        congr 1
        field_simp

/-- The local norm of a square: `‖f²‖_{p,B} = ‖f‖²_{2p,B}`. -/
theorem localNorm_sq {p : ℝ} (hp : 0 < p) (B : Finset (Site d)) (f : Site d → ℝ≥0∞) :
    localNorm p B (fun x => f x ^ 2) = localNorm (2 * p) B f ^ 2 := by
  simp only [localNorm]
  have h1 : ∀ x, (f x ^ 2) ^ p = f x ^ (2 * p) := fun x => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  simp only [h1, avg]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  congr 1
  push_cast
  field_simp

/-- If a site `y` of the cube is off the vertex boundary, then every edge `(x, j)` whose coordinates
other than `j` agree with those of `y` lies in no face of the cube. -/
theorem faceCount_eq_zero_of_not_mem_vertexBoundary_of_eq {z x y : Site d} {L : ℕ}
    (hy : y ∈ latticeCube z L) (hyb : y ∉ vertexBoundary z L) (j : Fin d)
    (hxy : ∀ i, i ≠ j → x i = y i) : faceCount z L (x, j) = 0 := by
  classical
  unfold faceCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro i - ⟨hij, hi⟩
  apply hyb
  dsimp only at hi
  rw [hxy i hij] at hi
  rcases hi with hi | hi
  · refine mem_vertexBoundary_of_unit_not_mem hy i (Or.inr fun h => ?_)
    have := ((mem_latticeCube_iff_coord z _ L).1 h i).1
    simp only [Pi.sub_apply, unit, Pi.single_eq_same] at this
    omega
  · refine mem_vertexBoundary_of_unit_not_mem hy i (Or.inl fun h => ?_)
    have := ((mem_latticeCube_iff_coord z _ L).1 h i).2
    simp only [Pi.add_apply, unit, Pi.single_eq_same] at this
    omega

/-- For `h` vanishing on the vertex boundary, the face weight may be dropped from the energy
summand of an edge of the cube. -/
theorem faceWeight_mul_sq_eq {c : Edge d → ℝ} {z : Site d} {L : ℕ} {h : Site d → ℝ}
    (hh : ∀ x ∈ vertexBoundary z L, h x = 0) {e : Edge d} (he : e ∈ edgesOf z L) :
    faceWeight z L e * c e * (h e.tgt - h e.src) ^ 2 = c e * (h e.tgt - h e.src) ^ 2 := by
  obtain ⟨x, j⟩ := e
  obtain ⟨h1, h2⟩ := (mem_edgesOf_iff z L x j).1 he
  by_cases hb : x ∈ vertexBoundary z L ∧ x + unit j ∈ vertexBoundary z L
  · simp only [Edge.tgt, Edge.src, hh x hb.1, hh _ hb.2]
    simp
  · have hw : faceWeight z L (x, j) = 1 := by
      rw [faceWeight]
      rcases not_and_or.1 hb with hb | hb
      · rw [faceCount_eq_zero_of_not_mem_vertexBoundary_of_eq h1 hb j fun _ _ => rfl, pow_zero]
      · rw [faceCount_eq_zero_of_not_mem_vertexBoundary_of_eq h2 hb j fun i hi => by
          simp [unit, hi], pow_zero]
    rw [hw, one_mul]

/-- The edge sum of the extension by zero of a function vanishing on the vertex boundary of the
cube is the edge sum of the function over the edges of the cube. -/
theorem sum_gradient_extend_eq {c : Edge d → ℝ} {z : Site d} {L : ℕ} {h v : Site d → ℝ}
    (hh : ∀ x ∈ vertexBoundary z L, h x = 0) (hin : ∀ x ∈ latticeCube z L, v x = h x)
    (hout : ∀ x, x ∉ latticeCube z L → v x = 0) :
    ∑ x ∈ latticeCube (z - fun _ => 1) (L + 1), ∑ j : Fin d,
      c (x, j) * (v (x + unit j) - v x) ^ 2 =
    ∑ e ∈ edgesOf z L, c e * (h e.tgt - h e.src) ^ 2 := by
  classical
  rw [← Finset.sum_product' (f := fun x j => c (x, j) * (v (x + unit j) - v x) ^ 2)]
  symm
  have hsub : edgesOf z L ⊆ latticeCube (z - fun _ => 1) (L + 1) ×ˢ Finset.univ := by
    rintro ⟨x, j⟩ he
    exact Finset.mem_product.2 ⟨latticeCube_subset_shift z L ((mem_edgesOf_iff z L x j).1 he).1,
      Finset.mem_univ _⟩
  calc ∑ e ∈ edgesOf z L, c e * (h e.tgt - h e.src) ^ 2
      = ∑ e ∈ edgesOf z L, c e * (v e.tgt - v e.src) ^ 2 := by
        refine Finset.sum_congr rfl fun e he => ?_
        obtain ⟨x, j⟩ := e
        obtain ⟨h1, h2⟩ := (mem_edgesOf_iff z L x j).1 he
        simp only [Edge.tgt, Edge.src, hin x h1, hin _ h2]
    _ = _ := by
        refine Finset.sum_subset hsub fun e _ hn => ?_
        obtain ⟨x, j⟩ := e
        rw [mem_edgesOf_iff] at hn
        by_cases hx : x ∈ latticeCube z L
        · have hy : x + unit j ∉ latticeCube z L := fun hy => hn ⟨hx, hy⟩
          have h0 := hh x (mem_vertexBoundary_of_unit_not_mem hx j (Or.inl hy))
          simp only [Edge.tgt, Edge.src, hout _ hy, hin x hx, h0]
          simp
        · by_cases hy : x + unit j ∈ latticeCube z L
          · have h0 := hh _ (mem_vertexBoundary_of_unit_not_mem hy j
              (Or.inr (by simpa using hx)))
            simp only [Edge.tgt, Edge.src, hout _ hx, hin _ hy, h0]
            simp
          · simp only [Edge.tgt, Edge.src, hout _ hx, hout _ hy]
            simp

/-- **The local corrector estimate** (e:local-corrector): there is `C(d)`
such that for positive conductances, nonnegative weights `m`, every lattice cube `B` of side
`ℓ ≥ 1` and every `h` vanishing on the vertex boundary of `B`,
`avg_B m h² ≤ C ℓ² ‖m‖_{2d,B} ‖ν‖_{2d,B} ℰ_B(h)`. -/
theorem local_corrector (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : Edge d → ℝ), (∀ e, 0 < c e) → ∀ (m : Site d → ℝ), (∀ x, 0 ≤ m x) →
      ∀ (z : Site d) (ℓ : ℕ), 1 ≤ ℓ → ∀ h : Site d → ℝ, (∀ x ∈ vertexBoundary z ℓ, h x = 0) →
        avg (latticeCube z ℓ) (fun x => ENNReal.ofReal (m x * h x ^ 2)) ≤
          ENNReal.ofReal (C * (ℓ : ℝ) ^ 2) *
            localNorm (2 * d) (latticeCube z ℓ) (fun x => ENNReal.ofReal (m x)) *
            localNorm (2 * d) (latticeCube z ℓ) (nuField c) *
            ENNReal.ofReal (cubeEnergy c z ℓ h) := by
  obtain ⟨C, hC0, hC⟩ := weighted_sobolev hd
  refine ⟨C, hC0, ?_⟩
  intro c hc m hm z ℓ hℓ h hh
  have hD : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hD1 : (0 : ℝ) < 2 * d - 1 := by linarith
  have hD3 : (0 : ℝ) < 2 * d - 3 := by linarith
  have hD0 : (0 : ℝ) < d := by linarith
  have hcard : (latticeCube z ℓ).card ≠ 0 := by
    rw [latticeCube, card_qbox]
    positivity
  have hcardR : ((latticeCube z ℓ).card : ℝ) = ((ℓ : ℝ) + 1) ^ d := by
    rw [latticeCube, card_qbox]
    push_cast
    ring
  obtain ⟨v, hv⟩ : ∃ v : Site d → ℝ, v = fun x => if x ∈ latticeCube z ℓ then h x else 0 :=
    ⟨_, rfl⟩
  have hin : ∀ x ∈ latticeCube z ℓ, v x = h x := fun x hx => by rw [hv]; exact if_pos hx
  have hout : ∀ x, x ∉ latticeCube z ℓ → v x = 0 := fun x hx => by rw [hv]; exact if_neg hx
  have hsob := hC c hc z ℓ hℓ v hout
  have hconj : (2 * (d : ℝ)).HolderConjugate (2 * d / (2 * d - 1)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨by linarith, ?_⟩
    field_simp
    ring
  -- Hölder
  have h1 : avg (latticeCube z ℓ) (fun x => ENNReal.ofReal (m x * h x ^ 2)) =
      avg (latticeCube z ℓ) (fun x => ENNReal.ofReal (m x) * (ENNReal.ofReal |h x|) ^ 2) := by
    refine congrArg _ (funext fun x => ?_)
    rw [ENNReal.ofReal_mul (hm x), ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have h2 := avg_mul_le_localNorm_mul_localNorm hconj hcard (fun x => ENNReal.ofReal (m x))
    (fun x => (ENNReal.ofReal |h x|) ^ 2)
  rw [localNorm_sq (by positivity)] at h2
  -- monotonicity of the exponent
  have h3 : localNorm (2 * (2 * (d : ℝ) / (2 * d - 1))) (latticeCube z ℓ)
      (fun x => ENNReal.ofReal |h x|) ≤
      localNorm (4 * d / (2 * d - 3)) (latticeCube z ℓ) (fun x => ENNReal.ofReal |h x|) := by
    refine localNorm_le_localNorm_of_le (by positivity) ?_ hcard _
    have e1 : 2 * (2 * (d : ℝ) / (2 * d - 1)) = 4 * d / (2 * d - 1) := by
      field_simp
      ring
    rw [e1, div_le_div_iff₀ hD1 hD3]
    nlinarith
  have h4 : localNorm (4 * d / (2 * d - 3)) (latticeCube z ℓ) (fun x => ENNReal.ofReal |h x|) =
      localNorm (4 * d / (2 * d - 3)) (latticeCube z ℓ) (fun x => ENNReal.ofReal |v x|) :=
    localNorm_congr fun x hx => by rw [hin x hx]
  -- the energy
  have h5 : ((latticeCube z ℓ).card : ℝ)⁻¹ * ∑ x ∈ latticeCube (z - fun _ => 1) (ℓ + 1),
      ∑ j : Fin d, c (x, j) * (v (x + unit j) - v x) ^ 2 ≤ cubeEnergy c z ℓ h := by
    rw [sum_gradient_extend_eq hh hin hout]
    have hT : ∑ e ∈ edgesOf z ℓ, c e * (h e.tgt - h e.src) ^ 2 =
        ∑ e ∈ edgesOf z ℓ, faceWeight z ℓ e * c e * (h e.tgt - h e.src) ^ 2 :=
      Finset.sum_congr rfl fun e he => (faceWeight_mul_sq_eq hh he).symm
    have hT0 : 0 ≤ ∑ e ∈ edgesOf z ℓ, faceWeight z ℓ e * c e * (h e.tgt - h e.src) ^ 2 := by
      refine Finset.sum_nonneg fun e _ => ?_
      have : 0 ≤ faceWeight z ℓ e := by unfold faceWeight; positivity
      have := hc e
      positivity
    have hℓ0 : (0 : ℝ) < (ℓ : ℝ) ^ d := by
      have : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
      positivity
    rw [hT, hcardR, cubeEnergy]
    refine mul_le_mul_of_nonneg_right ?_ hT0
    refine inv_anti₀ hℓ0 ?_
    exact pow_le_pow_left₀ (by positivity) (by linarith) d
  calc avg (latticeCube z ℓ) (fun x => ENNReal.ofReal (m x * h x ^ 2))
      = avg (latticeCube z ℓ) (fun x => ENNReal.ofReal (m x) * (ENNReal.ofReal |h x|) ^ 2) := h1
    _ ≤ localNorm (2 * d) (latticeCube z ℓ) (fun x => ENNReal.ofReal (m x)) *
          localNorm (2 * (2 * (d : ℝ) / (2 * d - 1))) (latticeCube z ℓ)
            (fun x => ENNReal.ofReal |h x|) ^ 2 := h2
    _ ≤ localNorm (2 * d) (latticeCube z ℓ) (fun x => ENNReal.ofReal (m x)) *
          localNorm (4 * d / (2 * d - 3)) (latticeCube z ℓ)
            (fun x => ENNReal.ofReal |v x|) ^ 2 := by
        rw [← h4]
        gcongr
    _ ≤ localNorm (2 * d) (latticeCube z ℓ) (fun x => ENNReal.ofReal (m x)) *
          (ENNReal.ofReal (C * (ℓ : ℝ) ^ 2) * localNorm (2 * d) (latticeCube z ℓ) (nuField c) *
            ENNReal.ofReal (cubeEnergy c z ℓ h)) := by
        gcongr
        exact hsob.trans (by gcongr)
    _ = _ := by ring

end LatticeHC

end
