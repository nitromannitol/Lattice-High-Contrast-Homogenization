import LatticeHC.Support.TwoScale.FluctPairing
import LatticeHC.Support.TwoScale.MomentTerms
import LatticeHC.Support.TwoScale.TrialEnergyPointwise

/-!
# The second moment of the energy of the solution minus the trial function

Step 4 of the proof of `e:general-dirichlet` and `e:general-bracket`: the energy `Z = ℰ_L(u_L − φ)`
is at most `G = 2Q + 4(K₁² + d²K₂²) W` with `Q` the bracket and `W = L^{−d} Σ_e w_e c_e` (the
pointwise bound is `energy_sub_trial_le_pointwise` in `TrialEnergyPointwise`), and `E G²
≤ C M² (B⁴ + (K₁² + K₂²)²)` by the first bound of (H3) and moments of `c`.
-/

open LatticeProb MeasureTheory

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- **The second moment from the `L²` norm**: if `‖f‖_{L²(μ)} ≤ X` then `∫⁻ ofReal(f²) ≤ X²` (no
measurability of `f` is needed, since `eLpNorm` is defined through a lower integral). -/
private theorem lintegral_ofReal_sq_le_sq_of_eLpNorm_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → ℝ) (X : ENNReal) (h : eLpNorm f 2 μ ≤ X) :
    ∫⁻ ω, ENNReal.ofReal (f ω ^ 2) ∂μ ≤ X ^ 2 := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)] at h
  have h2 := ENNReal.rpow_le_rpow h (show (0 : ℝ) ≤ 2 by norm_num)
  rw [← ENNReal.rpow_mul] at h2
  have e1 : ∀ ω, ‖f ω‖ₑ ^ (ENNReal.toReal 2) = ENNReal.ofReal (f ω ^ 2) := by
    intro ω
    rw [Real.enorm_eq_ofReal_abs, ENNReal.toReal_ofNat, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _)
      (by norm_num)]
    simp
  simp only [e1] at h2
  simpa [ENNReal.toReal_ofNat, ENNReal.rpow_two] using h2

/-- **The second moment of the conductance average**: for `E c^{2} ≤ M²`, the average
`W = L^{−d} Σ_e w_e c_e` satisfies `E W² ≤ d² M²` (`cubeMean_pow_le` for the face weights, which
add up to `d L^d`). -/
private theorem lintegral_ofReal_sq_conductance_avg_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (c : Ω → Edge d → ℝ) (hc : ∀ ω e, 0 < c ω e)
    (hcm : ∀ e, Measurable fun ω => c ω e) (M : ℝ) (hM0 : 0 ≤ M) (hM : MomentBound μ c M 2)
    (L : ℕ) (hL : 1 ≤ L) :
    ∫⁻ ω, ENNReal.ofReal ((((L : ℝ) ^ d)⁻¹ * ∑ e ∈ edgesOf (0 : Site d) L,
        faceWeight 0 L e * c ω e) ^ 2) ∂μ ≤ ENNReal.ofReal ((d : ℝ) ^ 2 * M ^ 2) := by
  have hL0 : (0 : ℝ) < L := by
    have : 0 < L := by omega
    exact_mod_cast this
  have hLd : (0 : ℝ) < (L : ℝ) ^ d := pow_pos hL0 d
  have hmom : ∀ e, ∫⁻ ω, ENNReal.ofReal (c ω e ^ 2) ∂μ ≤ ENNReal.ofReal (M ^ 2) := by
    intro e
    have h := (hM e).1
    have e1 : ∀ ω, ENNReal.ofReal (c ω e) ^ (2 : ℝ) = ENNReal.ofReal (c ω e ^ 2) := fun ω => by
      rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (hc ω e).le]
    have e2 : ENNReal.ofReal M ^ (2 : ℝ) = ENNReal.ofReal (M ^ 2) := by
      rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow hM0]
    simpa only [e1, e2] using h
  obtain ⟨a, ha⟩ : ∃ a : Edge d → ℝ, ∀ e, a e = (d : ℝ) * (((L : ℝ) ^ d)⁻¹ * faceWeight 0 L e) :=
    ⟨_, fun e => rfl⟩
  have ha0 : ∀ e, 0 ≤ a e := fun e => by
    rw [ha]
    have := faceWeight_nonneg 0 L e
    positivity
  have hsa : ∑ e ∈ edgesOf (0 : Site d) L, a e = (d : ℝ) ^ 2 := by
    simp only [ha]
    rw [← Finset.mul_sum, ← Finset.mul_sum, sum_edgesOf_faceWeight_eq 0 hL]
    field_simp
  have hmeas : ∀ e ∈ edgesOf (0 : Site d) L,
      Measurable fun ω => ENNReal.ofReal (a e) * ENNReal.ofReal (c ω e ^ 2) := fun e _ =>
    ((hcm e).pow_const 2).ennreal_ofReal.const_mul _
  calc ∫⁻ ω, ENNReal.ofReal ((((L : ℝ) ^ d)⁻¹ * ∑ e ∈ edgesOf (0 : Site d) L,
          faceWeight 0 L e * c ω e) ^ 2) ∂μ
      ≤ ∫⁻ ω, ∑ e ∈ edgesOf (0 : Site d) L,
          ENNReal.ofReal (a e) * ENNReal.ofReal (c ω e ^ 2) ∂μ := by
        refine lintegral_mono fun ω => ?_
        have hmean : (((L : ℝ) ^ d)⁻¹ * ∑ e ∈ edgesOf (0 : Site d) L,
            faceWeight 0 L e * c ω e) ^ 2 ≤ (d : ℝ) * (((L : ℝ) ^ d)⁻¹ *
            ∑ e ∈ edgesOf (0 : Site d) L, faceWeight 0 L e * c ω e ^ 2) := by
          simpa only [Nat.add_one_sub_one, pow_one] using
            cubeMean_pow_le (c ω) (fun e => (hc ω e).le) 0 hL (n := 2) (by norm_num)
        refine (ENNReal.ofReal_le_ofReal hmean).trans ?_
        have : (d : ℝ) * (((L : ℝ) ^ d)⁻¹ * ∑ e ∈ edgesOf (0 : Site d) L,
            faceWeight 0 L e * c ω e ^ 2) = ∑ e ∈ edgesOf (0 : Site d) L, a e * c ω e ^ 2 := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [ha]
          ring
        rw [this, ENNReal.ofReal_sum_of_nonneg fun e _ => mul_nonneg (ha0 e) (sq_nonneg _)]
        exact le_of_eq (Finset.sum_congr rfl fun e _ => ENNReal.ofReal_mul (ha0 e))
    _ = ∑ e ∈ edgesOf (0 : Site d) L,
          ENNReal.ofReal (a e) * ∫⁻ ω, ENNReal.ofReal (c ω e ^ 2) ∂μ := by
        rw [lintegral_finsetSum _ hmeas]
        exact Finset.sum_congr rfl fun e _ => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ∑ e ∈ edgesOf (0 : Site d) L, ENNReal.ofReal (a e) * ENNReal.ofReal (M ^ 2) :=
        Finset.sum_le_sum fun e _ => by gcongr; exact hmom e
    _ = ENNReal.ofReal ((d : ℝ) ^ 2 * M ^ 2) := by
        rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun e _ => ha0 e,
          ← ENNReal.ofReal_mul (Finset.sum_nonneg fun e _ => ha0 e), hsa]

/-- Pointwise, `(2q + 4Kw)² ≤ 8q² + 32K²w²`. -/
private theorem sq_two_mul_add_le (q w K : ℝ) :
    (2 * q + 4 * K * w) ^ 2 ≤ 8 * q ^ 2 + 32 * K ^ 2 * w ^ 2 := by
  nlinarith [sq_nonneg (2 * q - 4 * K * w)]

/-- **The `L²` norm of the bracket from (H3)**: applying the first bound of (H3) to
`a = L^{−(d+2)/2} F 1_{U_L}`, the bracket `Q = L^{−(d+2)} (mF)ᵀ g_{U_L} (mF)` has `L²` norm at most
`M 𝒦(a) ≤ M C_p B²`, since `𝒦(a) ≤ B² L^{−(d+2)} Σ_{x,y ∈ U_L} (1 + |x − y|)^{2−d}`. -/
private theorem eLpNorm_bracket_le (hd : 3 ≤ d) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (c : Ω → Edge d → ℝ) (m : Ω → Site d → ℝ) (M : ℝ) (hM0 : 0 ≤ M)
    (hH3 : ∀ (U : Finset (Site d)) (a : Site d → ℝ), (∀ x, x ∉ U → a x = 0) →
        eLpNorm (fun ω => ∑ x ∈ U, ∑ z ∈ U,
            m ω x * a x * dirichletGreen (c ω) U x z * (m ω z * a z)) 2 μ ≤
          ENNReal.ofReal (M * kernelForm U a))
    (L : ℕ) (hL : 1 ≤ L) (F : Site d → ℝ) (B : ℝ) (hB : 0 ≤ B) (hF : ∀ x, |F x| ≤ B) :
    eLpNorm (fun ω => (L : ℝ) ^ (-((d : ℝ) + 2)) * ∑ x ∈ openBox d L, ∑ z ∈ openBox d L,
        m ω x * F x * dirichletGreen (c ω) (openBox d L) x z * (m ω z * F z)) 2 μ ≤
      ENNReal.ofReal (M * ((1 + 4 * (d : ℝ) * 3 ^ (d - 1)) * B ^ 2)) := by
  have hL0 : (0 : ℝ) < L := by
    have : 0 < L := by omega
    exact_mod_cast this
  have hLd2 : (0 : ℝ) < (L : ℝ) ^ (d + 2) := pow_pos hL0 _
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt (((L : ℝ) ^ (d + 2))⁻¹) := ⟨_, rfl⟩
  have hs2 : s ^ 2 = ((L : ℝ) ^ (d + 2))⁻¹ := by
    rw [hs]
    exact Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ s := by
    rw [hs]
    exact Real.sqrt_nonneg _
  obtain ⟨a, ha⟩ : ∃ a : Site d → ℝ, ∀ x, a x = if x ∈ openBox d L then F x * s else 0 :=
    ⟨_, fun x => rfl⟩
  have h := hH3 (openBox d L) a (fun x hx => by rw [ha, if_neg hx])
  have hfun : (fun ω => (L : ℝ) ^ (-((d : ℝ) + 2)) * ∑ x ∈ openBox d L, ∑ z ∈ openBox d L,
        m ω x * F x * dirichletGreen (c ω) (openBox d L) x z * (m ω z * F z)) =
      fun ω => ∑ x ∈ openBox d L, ∑ z ∈ openBox d L,
        m ω x * a x * dirichletGreen (c ω) (openBox d L) x z * (m ω z * a z) := by
    funext ω
    rw [Real.rpow_neg hL0.le, show (d : ℝ) + 2 = ((d + 2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [ha, ha, if_pos hx, if_pos hz, ← hs2]
    ring
  rw [hfun]
  refine h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hM0))
  unfold kernelForm
  have hBs : ∀ x ∈ openBox d L, ∀ y ∈ openBox d L, |a x * a y| ≤ B ^ 2 * s ^ 2 := by
    intro x hx y hy
    rw [ha, ha, if_pos hx, if_pos hy,
      show F x * s * (F y * s) = F x * F y * s ^ 2 by ring, abs_mul, abs_mul,
      abs_of_nonneg (sq_nonneg s)]
    have h1 := hF x
    have h2 := hF y
    have h3 : |F x| * |F y| ≤ B * B := mul_le_mul h1 h2 (abs_nonneg _) hB
    nlinarith [sq_nonneg s]
  calc ∑ x ∈ openBox d L, ∑ y ∈ openBox d L, |a x * a y| * (1 + euclidNorm (x - y)) ^ (2 - (d : ℝ))
      ≤ ∑ x ∈ openBox d L, ∑ y ∈ openBox d L,
          B ^ 2 * s ^ 2 * (1 + euclidNorm (x - y)) ^ (2 - (d : ℝ)) := by
        refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => ?_
        exact mul_le_mul_of_nonneg_right (hBs x hx y hy)
          (Real.rpow_nonneg (by linarith [euclidNorm_nonneg (x - y)]) _)
    _ = B ^ 2 * s ^ 2 * ∑ x ∈ openBox d L, ∑ y ∈ openBox d L,
          (1 + euclidNorm (x - y)) ^ (2 - (d : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
    _ ≤ B ^ 2 * s ^ 2 * ((1 + 4 * (d : ℝ) * 3 ^ (d - 1)) * (L : ℝ) ^ (d + 2)) :=
        mul_le_mul_of_nonneg_left (sum_openBox_pair_rpow_two_sub_le hd L) (by positivity)
    _ = (1 + 4 * (d : ℝ) * 3 ^ (d - 1)) * B ^ 2 := by
        rw [hs2]
        field_simp

/-- **The second moment of the energy of `u_L − φ`** (Step 4 of the proof of
`e:general-dirichlet` and `e:general-bracket`): there is `C(d)` such that,
for a law with `E c^{±2} ≤ M²` (`M ≥ 1`) satisfying
the first bound of (H3), tiles of side `1 ≤ r ≤ L`, a deterministic `ū` vanishing off the box
with `|∇ū| ≤ K₁/L` on the cube and second differences at most `K₂/L²`, Dirichlet optimizers
`u_D(ω, y)` of slope `ξ_y`,
`|F| ≤ B`, and `u_L(ω)` vanishing off the box and solving `L² L_c u_L = mF` in it, the energy
`Z = ℰ_L(u_L − φ)` is at most `G = 2Q + 4(K₁² + d²K₂²) W` with `W = L^{−d} Σ_e w_e c_e`, and
`E G² ≤ C M² (B⁴ + (K₁² + K₂²)²)` (`G` is the majorant used in Hölder's inequality, since `Z`
need not be measurable): `Z ≤ 2ℰ_L(u_L) + 2ℰ_L(φ)`,
`ℰ_L(u_L) = Q = L^{−(d+2)} (mF)ᵀ g_{U_L} (mF)` has second moment at most `(M 𝒦(L^{−(d+2)/2}F))²`
`≤ C M² B⁴` by (H3), and `ℰ_L(φ) ≤ 2(K₁² + d²K₂²) L^{−d} Σ_e w_e c_e` (on the tiles
`∇φ = ∇u_D + δ` with `ℰ_□(u_D) ≤ ℰ_□(ξ·x)`, on the strip `∇φ = ∇ū`). -/
theorem exists_lintegral_sq_solution_trial_energy_le (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (c : Ω → Edge d → ℝ) (hc : ∀ ω e, 0 < c ω e), (∀ e, Measurable fun ω => c ω e) →
      ∀ (m : Ω → Site d → ℝ) (M : ℝ), 1 ≤ M → MomentBound μ c M 2 →
      (∀ (U : Finset (Site d)) (a : Site d → ℝ), (∀ x, x ∉ U → a x = 0) →
        eLpNorm (fun ω => ∑ x ∈ U, ∑ z ∈ U,
            m ω x * a x * dirichletGreen (c ω) U x z * (m ω z * a z)) 2 μ ≤
          ENNReal.ofReal (M * kernelForm U a)) →
      ∀ (D : ℝ) (L r : ℕ), 1 ≤ r → r ≤ L → ∀ (ū : Site d → ℝ) (K₁ K₂ : ℝ), 0 ≤ K₂ →
      (∀ e ∈ edgesOf (0 : Site d) L, |ū e.tgt - ū e.src| ≤ K₁ / L) →
      (∀ (x : Site d) (i j : Fin d), x ∈ latticeCube (0 : Site d) L →
        x + unit i ∈ latticeCube (0 : Site d) L → x + unit j ∈ latticeCube (0 : Site d) L →
        x + unit i + unit j ∈ latticeCube (0 : Site d) L →
        |ū (x + unit i + unit j) - ū (x + unit i) - ū (x + unit j) + ū x| ≤ K₂ / (L : ℝ) ^ 2) →
      (∀ x, x ∉ openBox d L → ū x = 0) →
      ∀ (uN uD : Ω → (Fin d → ℕ) → Site d → ℝ),
      (∀ ω y, IsOptimizerPair (c ω) (tileCorner r y) r (fun e _ => hc ω e) (tileSlope ū r y)
        (D • tileSlope ū r y) (uN ω y) (uD ω y)) →
      ∀ (F : Site d → ℝ) (B : ℝ), 0 ≤ B → (∀ x, |F x| ≤ B) →
      ∀ uL : Ω → Site d → ℝ, (∀ ω x, x ∉ openBox d L → uL ω x = 0) →
      (∀ ω, ∀ x ∈ openBox d L, (L : ℝ) ^ 2 * condLaplacian (c ω) (uL ω) x = m ω x * F x) →
      (∀ ω, (L : ℝ) ^ 2 * (((L : ℝ) ^ d)⁻¹ * ∑ x ∈ latticeCube (0 : Site d) L, ∑ j : Fin d,
            c ω (x, j) * ((uL ω (x + unit j) - trialFunction L r ū (uD ω) (x + unit j)) -
              (uL ω x - trialFunction L r ū (uD ω) x)) ^ 2) ≤
          2 * ((L : ℝ) ^ (-((d : ℝ) + 2)) * ∑ x ∈ openBox d L, ∑ z ∈ openBox d L,
            m ω x * F x * dirichletGreen (c ω) (openBox d L) x z * (m ω z * F z)) +
          4 * (K₁ ^ 2 + (d : ℝ) ^ 2 * K₂ ^ 2) *
            (((L : ℝ) ^ d)⁻¹ * ∑ e ∈ edgesOf (0 : Site d) L, faceWeight 0 L e * c ω e)) ∧
      ∫⁻ ω, ENNReal.ofReal ((2 * ((L : ℝ) ^ (-((d : ℝ) + 2)) * ∑ x ∈ openBox d L,
            ∑ z ∈ openBox d L,
              m ω x * F x * dirichletGreen (c ω) (openBox d L) x z * (m ω z * F z)) +
          4 * (K₁ ^ 2 + (d : ℝ) ^ 2 * K₂ ^ 2) *
            (((L : ℝ) ^ d)⁻¹ * ∑ e ∈ edgesOf (0 : Site d) L, faceWeight 0 L e * c ω e)) ^ 2) ∂μ ≤
        ENNReal.ofReal (C * M ^ 2 * (B ^ 4 + (K₁ ^ 2 + K₂ ^ 2) ^ 2)) := by
  refine ⟨8 * (1 + 4 * (d : ℝ) * 3 ^ (d - 1)) ^ 2 + 32 * (d : ℝ) ^ 6, by positivity, ?_⟩
  intro Ω _ μ _ c hc hcm m M hM1 hMB hH3 D L r hr hrL ū K₁ K₂ hK₂ hK₁ hK₂' hū0 uN uD hpair F B hB
    hF uL huL0 huL
  refine ⟨fun ω => energy_sub_trial_le_pointwise hd (c ω) (hc ω) (m ω) F D L r hr hrL ū K₁ K₂ hK₂
    hK₁ hK₂' hū0 (uN ω) (uD ω) (hpair ω) (uL ω) (huL0 ω) (huL ω), ?_⟩
  have hL1 : 1 ≤ L := hr.trans hrL
  have hM0 : 0 ≤ M := by linarith
  have hWm : Measurable fun ω => ((L : ℝ) ^ d)⁻¹ * ∑ e ∈ edgesOf (0 : Site d) L,
      faceWeight 0 L e * c ω e :=
    (Finset.measurable_sum _ fun e _ => (hcm e).const_mul _).const_mul _
  have hQ := lintegral_ofReal_sq_le_sq_of_eLpNorm_le μ _ _
    (eLpNorm_bracket_le hd μ c m M hM0 hH3 L hL1 F B hB hF)
  have hW := lintegral_ofReal_sq_conductance_avg_le μ c hc hcm M hM0 hMB L hL1
  have hCp : 0 ≤ 1 + 4 * (d : ℝ) * 3 ^ (d - 1) := by positivity
  rw [← ENNReal.ofReal_pow (by positivity : 0 ≤ M * ((1 + 4 * (d : ℝ) * 3 ^ (d - 1)) * B ^ 2))]
    at hQ
  refine (lintegral_ofReal_le_sum_mul_add_of_le μ (Finset.univ : Finset Unit) _ _
    (fun _ ω => (((L : ℝ) ^ d)⁻¹ * ∑ e ∈ edgesOf (0 : Site d) L, faceWeight 0 L e * c ω e) ^ 2)
    (fun _ => 32 * (K₁ ^ 2 + (d : ℝ) ^ 2 * K₂ ^ 2) ^ 2) (fun _ => (d : ℝ) ^ 2 * M ^ 2) 8 _
    (fun _ _ => by positivity) (fun _ _ => by positivity) (by norm_num) (by positivity)
    (fun _ _ => hWm.pow_const 2)
    (fun ω => (sq_two_mul_add_le _ _ _).trans (le_of_eq (by rw [Fintype.sum_unique]; ring)))
    (fun _ _ => hW) hQ).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [Fintype.sum_unique]
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
  have hKc : K₁ ^ 2 + (d : ℝ) ^ 2 * K₂ ^ 2 ≤ (d : ℝ) ^ 2 * (K₁ ^ 2 + K₂ ^ 2) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hd1) (sq_nonneg K₁)]
  have hKc2 : (K₁ ^ 2 + (d : ℝ) ^ 2 * K₂ ^ 2) ^ 2 ≤
      ((d : ℝ) ^ 2 * (K₁ ^ 2 + K₂ ^ 2)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hKc 2
  have h1 : 32 * (K₁ ^ 2 + (d : ℝ) ^ 2 * K₂ ^ 2) ^ 2 * ((d : ℝ) ^ 2 * M ^ 2) ≤
      32 * (d : ℝ) ^ 6 * M ^ 2 * (K₁ ^ 2 + K₂ ^ 2) ^ 2 := by
    have := mul_le_mul_of_nonneg_right hKc2 (by positivity : 0 ≤ 32 * ((d : ℝ) ^ 2 * M ^ 2))
    nlinarith
  have h2 : 0 ≤ 8 * (1 + 4 * (d : ℝ) * 3 ^ (d - 1)) ^ 2 * M ^ 2 * (K₁ ^ 2 + K₂ ^ 2) ^ 2 := by
    positivity
  have h3 : 0 ≤ 32 * (d : ℝ) ^ 6 * M ^ 2 * B ^ 4 := by positivity
  nlinarith

end LatticeHC

end
