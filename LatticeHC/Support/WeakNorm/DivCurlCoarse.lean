import LatticeHC.Support.WeakNorm.Cutoff
import LatticeHC.Support.WeakNorm.CutoffChildrenAvg
import LatticeHC.Support.WeakNorm.CutoffEnergyPointwise
import LatticeHC.Support.WeakNorm.CutoffLowerMean
import LatticeHC.Support.WeakNorm.ScaleMajorant

/-!
# The div–curl inequality in coarse terms

There are a depth `m₀`, cutoff values `ψ_y ∈ [0, C_ψ]` on the children of scale `n − m₀` of `□_n`
with average at least `2^{-d} − 2^{-d}/4`, and a constant `C` such that, for every conductance
field, the linear lower bound `cutoffLowerLinear` in the `J` values is at most `C
(gradMajorant)^{1/2} (fluxMajorant)^{1/2}`. Pointwise chain: AM–GM, the cutoff-energy lower bound
for the optimizer difference, the pairing bound, and the coarse majorants; no optimizer appears in
the statement.
-/

open LatticeProb Matrix Finset

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- **AM–GM for the linear lower bound**: `2 a √U √V ≤ t U + (a²/t) V` for `t > 0` and
`U, V ≥ 0`. -/
theorem two_mul_mul_sqrt_mul_sqrt_le (a t U V : ℝ) (ht : 0 < t) (hU : 0 ≤ U) (hV : 0 ≤ V) :
    2 * a * Real.sqrt U * Real.sqrt V ≤ t * U + a ^ 2 / t * V := by
  obtain ⟨u, hu, rfl⟩ : ∃ u, 0 ≤ u ∧ u ^ 2 = U := ⟨Real.sqrt U, Real.sqrt_nonneg _,
    Real.sq_sqrt hU⟩
  obtain ⟨v, hv, rfl⟩ : ∃ v, 0 ≤ v ∧ v ^ 2 = V := ⟨Real.sqrt V, Real.sqrt_nonneg _,
    Real.sq_sqrt hV⟩
  rw [Real.sqrt_sq hu, Real.sqrt_sq hv]
  have h : 0 ≤ (t * u - a * v) ^ 2 / t := by positivity
  have e : (t * u - a * v) ^ 2 / t = t * u ^ 2 + a ^ 2 / t * v ^ 2 - 2 * a * u * v := by
    field_simp
    ring
  linarith

/-- A depth `m₀` with `A / 3^{m₀} ≤ η` for any `A` and positive `η`. -/
theorem exists_depth_div_pow_le (A η : ℝ) (hη : 0 < η) :
    ∃ m₀ : ℕ, A / (3 : ℝ) ^ m₀ ≤ η := by
  obtain ⟨m₀, hm⟩ := pow_unbounded_of_one_lt (A / η) (by norm_num : (1 : ℝ) < 3)
  refine ⟨m₀, ?_⟩
  rw [div_lt_iff₀ hη] at hm
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- **Oscillation of the cutoff on a child**: if `|ψ(x + e_i) − ψ(x)| ≤ C_ψ 3^{−n}` and
`d C_ψ / 3^{m₀} ≤ η`, then `ψ` is within `η` of its value at the corner on each child
`3^{n−m₀} y + {0, …, 3^{n−m₀}}^d`. -/
theorem abs_cutoff_sub_child_le {ψ : Site d → ℝ} {Cψ : ℝ} (hC : 0 ≤ Cψ) {n m₀ : ℕ}
    (hmn : m₀ ≤ n) {η : ℝ}
    (hstep : ∀ (x : Site d) (i : Fin d), |ψ (x + unit i) - ψ x| ≤ Cψ * ((3 : ℝ) ^ n)⁻¹)
    (hη : d * Cψ / (3 : ℝ) ^ m₀ ≤ η) (y : Fin d → ℕ) {x : Site d}
    (hx : x ∈ latticeCube (fun i => ((3 ^ (n - m₀) : ℕ) : ℤ) * (y i : ℤ)) (3 ^ (n - m₀))) :
    |ψ x - ψ (fun i => ((3 ^ (n - m₀) : ℕ) : ℤ) * (y i : ℤ))| ≤ η := by
  have h := abs_sub_le_of_mem_latticeCube (B := Cψ * ((3 : ℝ) ^ n)⁻¹) (by positivity) hstep hx
  refine h.trans (le_trans (le_of_eq ?_) hη)
  obtain ⟨k, rfl⟩ : ∃ k, n = m₀ + k := ⟨n - m₀, by omega⟩
  rw [Nat.add_sub_cancel_left]
  push_cast
  rw [pow_add]
  field_simp

/-- The vertex average of `ψ` over `{0, …, L}^d` is `1` after transporting the side
`m N = L`, so the children's cutoff values have average at least `2^{-d} − η`. -/
theorem children_avg_ge_of_eq (m N L : ℕ) (hL : m * N = L) (hm : 1 ≤ m) (hN : 1 ≤ N)
    (ψ : Site d → ℝ) (ψc : (Fin d → ℕ) → ℝ) (η : ℝ) (hψ0 : ∀ x, 0 ≤ ψ x)
    (hψ1 : ((latticeCube (0 : Site d) L).card : ℝ)⁻¹ * ∑ x ∈ latticeCube (0 : Site d) L, ψ x = 1)
    (hψ : ∀ y ∈ Fintype.piFinset (fun _ : Fin d => Finset.range N),
      ∀ x ∈ latticeCube (fun i => (m : ℤ) * (y i : ℤ)) m, |ψ x - ψc y| ≤ η) :
    (1 / 2 : ℝ) ^ d - η ≤
      ((N : ℝ) ^ d)⁻¹ * ∑ y ∈ Fintype.piFinset (fun _ : Fin d => Finset.range N), ψc y := by
  subst hL
  exact avg_children_cutoff_ge m N hm hN ψ ψc η hψ0 hψ1 hψ

/-- **The linear lower bound is below the cutoff-weighted energy** of the optimizer difference
on `□ = {0, …, L}^d`, `L = m N` (`cutoff_energy_ge` followed by `2C_ψ√U√V ≤ tU + C_ψ²V/t`
with `t = 2^{-d}/4`, where `U = avg_y 2J_y ≥ 0` and `V = 2(avg_y J_y − J_□) ≥ 0`). -/
theorem cutoffLowerLinear_le_cubeAvg_cutoff (c : Edge d → ℝ) (hc : ∀ e, 0 < c e) (m N L : ℕ)
    (hL : m * N = L) (hm : 1 ≤ m) (hN : 1 ≤ N) (p q : Fin d → ℝ) (uN uD : Site d → ℝ)
    (huv : IsOptimizerPair c 0 L (fun e _ => hc e) p q uN uD)
    (uNc uDc : (Fin d → ℕ) → Site d → ℝ)
    (huvc : ∀ y, IsOptimizerPair c (fun i => (m : ℤ) * (y i : ℤ)) m (fun e _ => hc e) p q
      (uNc y) (uDc y))
    (ψ : Site d → ℝ) (ψc : (Fin d → ℕ) → ℝ) (η Cψ : ℝ)
    (hψ : ∀ y ∈ Fintype.piFinset (fun _ : Fin d => Finset.range N),
      ∀ x ∈ latticeCube (fun i => (m : ℤ) * (y i : ℤ)) m, |ψ x - ψc y| ≤ η)
    (hψc : ∀ y, 0 ≤ ψc y ∧ ψc y ≤ Cψ) :
    cutoffLowerLinear c hc m N p q ψc η ((1 / 2 : ℝ) ^ d / 4) Cψ ≤
      cubeAvg 0 L (fun e => ψ e.tgt * c e *
        ((uN e.tgt - uD e.tgt) - (uN e.src - uD e.src)) ^ 2) := by
  classical
  subst hL
  have hE := cutoff_energy_ge c hc m N hm hN p q uN uD huv uNc uDc huvc ψ ψc η Cψ hψ hψc
  have hm0 : 1 ≤ m * N := Nat.mul_pos hm hN
  have ht : (0 : ℝ) < (1 / 2 : ℝ) ^ d / 4 := by positivity
  have hNd : (0 : ℝ) ≤ ((N : ℝ) ^ d)⁻¹ := by positivity
  -- the two nonnegative quantities `U` and `V`
  have hJ : ∀ y : Fin d → ℕ, 0 ≤ jValue c (fun i => (m : ℤ) * (y i : ℤ)) m (fun e _ => hc e) p q :=
    fun y => by
      have h1 := (huvc y).cubeEnergy_eq hm
      have h2 := cubeEnergy_nonneg c (fun i => (m : ℤ) * (y i : ℤ)) m
        (fun e _ => hc e) (fun x => uNc y x - uDc y x)
      linarith
  have hU : 0 ≤ ((N : ℝ) ^ d)⁻¹ *
      ∑ y ∈ Fintype.piFinset (fun _ : Fin d => Finset.range N),
        2 * jValue c (fun i => (m : ℤ) * (y i : ℤ)) m (fun e _ => hc e) p q :=
    mul_nonneg hNd (Finset.sum_nonneg fun y _ => mul_nonneg (by norm_num) (hJ y))
  have hadd := avg_cubeEnergy_sub_optimizer_eq c hc 0 m N (m * N) rfl hm hN p q uN uD huv uNc uDc
    (fun y => by simpa only [zero_add] using huvc y)
  simp only [zero_add] at hadd
  have hV : 0 ≤ 2 * (((N : ℝ) ^ d)⁻¹ *
        ∑ y ∈ Fintype.piFinset (fun _ : Fin d => Finset.range N),
          jValue c (fun i => (m : ℤ) * (y i : ℤ)) m (fun e _ => hc e) p q -
        jValue c 0 (m * N) (fun e _ => hc e) p q) := by
    rw [← hadd]
    exact mul_nonneg hNd (Finset.sum_nonneg fun y _ =>
      cubeEnergy_nonneg c _ m (fun e _ => hc e) _)
  have hamgm := two_mul_mul_sqrt_mul_sqrt_le Cψ ((1 / 2 : ℝ) ^ d / 4) _ _ ht hU hV
  have hsplit : ((N : ℝ) ^ d)⁻¹ * ∑ y ∈ Fintype.piFinset (fun _ : Fin d => Finset.range N),
        (ψc y - (1 / 2 : ℝ) ^ d / 4) *
          (2 * jValue c (fun i => (m : ℤ) * (y i : ℤ)) m (fun e _ => hc e) p q) =
      ((N : ℝ) ^ d)⁻¹ * ∑ y ∈ Fintype.piFinset (fun _ : Fin d => Finset.range N),
          ψc y * (2 * jValue c (fun i => (m : ℤ) * (y i : ℤ)) m (fun e _ => hc e) p q) -
        (1 / 2 : ℝ) ^ d / 4 * (((N : ℝ) ^ d)⁻¹ *
          ∑ y ∈ Fintype.piFinset (fun _ : Fin d => Finset.range N),
            2 * jValue c (fun i => (m : ℤ) * (y i : ℤ)) m (fun e _ => hc e) p q) := by
    have e : ∀ y : Fin d → ℕ, (ψc y - (1 / 2 : ℝ) ^ d / 4) *
        (2 * jValue c (fun i => (m : ℤ) * (y i : ℤ)) m (fun e _ => hc e) p q) =
        ψc y * (2 * jValue c (fun i => (m : ℤ) * (y i : ℤ)) m (fun e _ => hc e) p q) -
          (1 / 2 : ℝ) ^ d / 4 *
            (2 * jValue c (fun i => (m : ℤ) * (y i : ℤ)) m (fun e _ => hc e) p q) :=
      fun y => by ring
    simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  have hcube : cubeAvg 0 (m * N) (fun e => ψ e.tgt * c e *
        ((uN e.tgt - uD e.tgt) - (uN e.src - uD e.src)) ^ 2) =
      (((m * N : ℕ) : ℝ) ^ d)⁻¹ * ∑ e ∈ edgesOf 0 (m * N),
        faceWeight 0 (m * N) e * ψ e.tgt * c e *
          ((uN e.tgt - uD e.tgt) - (uN e.src - uD e.src)) ^ 2 := by
    unfold cubeAvg
    congr 1
    exact Finset.sum_congr rfl fun e _ => by ring
  rw [hcube]
  refine le_trans ?_ hE
  unfold cutoffLowerLinear
  rw [hsplit]
  nlinarith [hamgm]

/-- **The div–curl inequality in coarse terms, pointwise**: there are a depth `m₀`, a cutoff bound
`C_ψ` and a constant `C` such that for every `n ≥ m₀ + 2` there are cutoff values `ψ_y ∈ [0, C_ψ]`
on the children of scale `n − m₀` of `□_n`, with average at least `2^{-d} − 2^{-d}/4`, for which
every conductance field satisfies `cutoffLowerLinear ≤ C (gradMajorant)^{1/2} (fluxMajorant)^{1/2}`:
the linear lower bound (AM–GM) is below the cutoff-weighted energy of the optimizer difference
(`cutoff_energy_ge`), which the pairing bound and the coarse majorants bound above. -/
theorem exists_divCurl_coarse :
    ∃ (m₀ : ℕ) (Cψ C : ℝ), 0 ≤ Cψ ∧ 0 ≤ C ∧ ∀ n : ℕ, m₀ + 2 ≤ n →
      ∃ ψc : (Fin d → ℕ) → ℝ, (∀ y, 0 ≤ ψc y ∧ ψc y ≤ Cψ) ∧
        (1 / 2 : ℝ) ^ d - (1 / 2 : ℝ) ^ d / 4 ≤ (((3 ^ m₀ : ℕ) : ℝ) ^ d)⁻¹ *
          ∑ y ∈ Fintype.piFinset (fun _ : Fin d => range (3 ^ m₀)), ψc y ∧
        ∀ (c : Edge d → ℝ) (hc : ∀ e, 0 < c e) (p q : Fin d → ℝ),
          cutoffLowerLinear c hc (3 ^ (n - m₀)) (3 ^ m₀) p q ψc ((1 / 2 : ℝ) ^ d / 4)
              ((1 / 2 : ℝ) ^ d / 4) Cψ ≤
            C * Real.sqrt (gradMajorant c hc n p q) * Real.sqrt (fluxMajorant c hc n p q) := by
  classical
  obtain ⟨Cc, hCc, hcut⟩ := exists_cubeCutoff (d := d)
  obtain ⟨C, hC, hP⟩ := exists_cutoff_energy_le_pairing (d := d) Cc Cc
  obtain ⟨m₀, hm₀⟩ := exists_depth_div_pow_le ((d : ℝ) * Cc) ((1 / 2 : ℝ) ^ d / 4) (by positivity)
  refine ⟨m₀, Cc, C, hCc, hC, fun n hn => ?_⟩
  obtain ⟨ψ, hψb, hsupp, hstep, hsecond, havg⟩ := hcut n (by omega)
  have hmn : m₀ ≤ n := by omega
  have hm : 1 ≤ 3 ^ (n - m₀) := Nat.one_le_pow _ _ (by norm_num)
  have hN : 1 ≤ 3 ^ m₀ := Nat.one_le_pow _ _ (by norm_num)
  have hL : 3 ^ (n - m₀) * 3 ^ m₀ = 3 ^ n := by
    rw [← pow_add]
    congr 1
    omega
  have hosc : ∀ y ∈ Fintype.piFinset (fun _ : Fin d => Finset.range (3 ^ m₀)),
      ∀ x ∈ latticeCube (fun i => ((3 ^ (n - m₀) : ℕ) : ℤ) * (y i : ℤ)) (3 ^ (n - m₀)),
        |ψ x - ψ (fun i => ((3 ^ (n - m₀) : ℕ) : ℤ) * (y i : ℤ))| ≤ (1 / 2 : ℝ) ^ d / 4 :=
    fun y _ x hx => abs_cutoff_sub_child_le hCc hmn hstep hm₀ y hx
  refine ⟨fun y => ψ (fun i => ((3 ^ (n - m₀) : ℕ) : ℤ) * (y i : ℤ)),
    fun y => hψb _, children_avg_ge_of_eq _ _ (3 ^ n) hL hm hN ψ _ _ (fun x => (hψb x).1) havg
      hosc, ?_⟩
  intro c hc p q
  -- optimizer pairs on `□_n`, on its triadic subcubes (in particular on the children)
  obtain ⟨uN, uD, huv⟩ := exists_isOptimizerPair c (0 : Site d) (3 ^ n) (fun e _ => hc e) p q
  have hex : ∀ (k : ℕ) (y : Fin d → ℕ), ∃ uN uD : Site d → ℝ,
      IsOptimizerPair c (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc e) p q uN uD :=
    fun k y => exists_isOptimizerPair c _ _ _ p q
  choose uNs uDs huvs using hex
  have h1 := cutoffLowerLinear_le_cubeAvg_cutoff c hc (3 ^ (n - m₀)) (3 ^ m₀) (3 ^ n) hL hm hN
    p q uN uD huv (uNs (n - m₀)) (uDs (n - m₀))
    (fun y => by simpa only [triadicCorner, zero_add] using huvs (n - m₀) y) ψ
    (fun y => ψ (fun i => ((3 ^ (n - m₀) : ℕ) : ℤ) * (y i : ℤ))) ((1 / 2 : ℝ) ^ d / 4) Cc hosc
    (fun y => hψb _)
  have hn1 : 1 ≤ 3 ^ n := Nat.one_le_pow _ _ (by norm_num)
  have hpos : ∀ k : ℕ, 1 ≤ (3 : ℤ) ^ k := fun k => one_le_pow₀ (by norm_num)
  have h2 := hP n c (fun x => uN x - uD x) ψ (huv.condLaplacian_eq_zero hn1)
    (fun x hx i => by
      obtain ⟨h3, h4⟩ := hsupp x hx i
      have h5 := hpos (n - 2)
      push_cast
      exact ⟨by linarith, by linarith⟩)
    (fun x i => by simpa [div_eq_mul_inv] using hstep x i)
    (fun x i j => by simpa [div_eq_mul_inv] using hsecond x i j)
  obtain ⟨hg, hf⟩ := scaleSums_le_majorants c hc n p q uN uD huv uNs uDs huvs
  refine h1.trans (h2.trans ?_)
  gcongr

end LatticeHC

end
