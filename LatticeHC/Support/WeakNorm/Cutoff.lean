import LatticeHC.Support.WeakNorm.TorusCalculus

/-!
# The cutoff of the div–curl estimate

An explicit cutoff on `□_n = {0, …, 3^n}^d`: `ψ ≥ 0`,
bounded by `C(d)`, vanishing within distance `3^{n−2}` of the faces, with `|∇ψ| ≤ C 3^{−n}`, second
differences `≤ C 3^{−2n}`, and vertex average exactly `1`. It is a normalized product of one-
dimensional profiles, each the indicator of an interval smoothed twice by a box average of width
`3^{n−2}`, so that every bound is a telescoping identity.
-/

open LatticeProb

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- The sum `f t + f (t - 1) + ⋯ + f (t - m + 1)` of `m` consecutive values (a box filter). -/
def boxSum (m : ℕ) (f : ℤ → ℝ) (t : ℤ) : ℝ := ∑ s ∈ Finset.range m, f (t - s)

/-- Summing over `m` consecutive values turns a unit step into the difference of two values. -/
lemma boxSum_succ_sub (m : ℕ) (f : ℤ → ℝ) (t : ℤ) :
    boxSum m f (t + 1) - boxSum m f t = f (t + 1) - f (t + 1 - m) := by
  induction m with
  | zero => simp [boxSum]
  | succ m ih =>
    have h1 : boxSum (m + 1) f (t + 1) = boxSum m f (t + 1) + f (t + 1 - m) := by
      simp [boxSum, Finset.sum_range_succ]
    have h2 : boxSum (m + 1) f t = boxSum m f t + f (t - m) := by
      simp [boxSum, Finset.sum_range_succ]
    have h3 : t + 1 - ((m + 1 : ℕ) : ℤ) = t - m := by push_cast; ring
    rw [h1, h2, h3]
    linarith [ih]

/-- `boxSum_succ_sub` with the arguments given by equations. -/
lemma boxSum_sub_of_eq (m : ℕ) (f : ℤ → ℝ) {u v w : ℤ} (hv : v = u + 1) (hw : w = u + 1 - m) :
    boxSum m f v - boxSum m f u = f v - f w := by
  subst hv hw
  exact boxSum_succ_sub m f u

/-- A box sum of nonnegative values is nonnegative. -/
lemma boxSum_nonneg {m : ℕ} {f : ℤ → ℝ} (hf : ∀ t, 0 ≤ f t) (t : ℤ) : 0 ≤ boxSum m f t :=
  Finset.sum_nonneg fun _ _ => hf _

/-- A box sum of values at most `c` is at most `m c`. -/
lemma boxSum_le {m : ℕ} {f : ℤ → ℝ} {c : ℝ} (hf : ∀ t, f t ≤ c) (t : ℤ) :
    boxSum m f t ≤ m * c := by
  calc boxSum m f t ≤ ∑ _s ∈ Finset.range m, c := Finset.sum_le_sum fun s _ => hf _
    _ = m * c := by simp

/-- A box sum vanishes when all the values it sums vanish. -/
lemma boxSum_eq_zero {m : ℕ} {f : ℤ → ℝ} {t : ℤ} (h : ∀ s : ℕ, s < m → f (t - s) = 0) :
    boxSum m f t = 0 :=
  Finset.sum_eq_zero fun s hs => h s (Finset.mem_range.1 hs)

/-- The indicator of the integer interval `[a, b)`. -/
def intervalIndicator (a b : ℤ) (u : ℤ) : ℝ := if a ≤ u ∧ u < b then 1 else 0

/-- The indicator of `[a, b)` is nonnegative. -/
lemma intervalIndicator_nonneg (a b u : ℤ) : 0 ≤ intervalIndicator a b u := by
  unfold intervalIndicator
  split_ifs <;> norm_num

/-- The indicator of `[a, b)` is at most one. -/
lemma intervalIndicator_le_one (a b u : ℤ) : intervalIndicator a b u ≤ 1 := by
  unfold intervalIndicator
  split_ifs <;> norm_num

/-- The indicator of `[a, b)` smoothed by two box filters of width `m`, normalized by `m⁻²`: a
discrete ramp with increments `O(m⁻¹)` and second differences `O(m⁻²)`. -/
def smoothedIndicator (m : ℕ) (a b : ℤ) (t : ℤ) : ℝ :=
  boxSum m (boxSum m (intervalIndicator a b)) t / (m : ℝ) ^ 2

/-- The once-filtered indicator takes values in `[0, m]`. -/
lemma boxSum_indicator_mem (m : ℕ) (a b t : ℤ) :
    0 ≤ boxSum m (intervalIndicator a b) t ∧ boxSum m (intervalIndicator a b) t ≤ m := by
  refine ⟨boxSum_nonneg (intervalIndicator_nonneg a b) t, ?_⟩
  simpa using boxSum_le (intervalIndicator_le_one a b) t

/-- The smoothed indicator is nonnegative. -/
lemma smoothedIndicator_nonneg (m : ℕ) (a b t : ℤ) : 0 ≤ smoothedIndicator m a b t :=
  div_nonneg (boxSum_nonneg (fun u => (boxSum_indicator_mem m a b u).1) t) (by positivity)

/-- The smoothed indicator is at most one. -/
lemma smoothedIndicator_le_one (m : ℕ) (a b t : ℤ) : smoothedIndicator m a b t ≤ 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [smoothedIndicator]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  unfold smoothedIndicator
  rw [div_le_one (by positivity)]
  calc boxSum m (boxSum m (intervalIndicator a b)) t ≤ m * m :=
        boxSum_le (fun u => (boxSum_indicator_mem m a b u).2) t
    _ = (m : ℝ) ^ 2 := by ring

/-- The increments of the smoothed indicator are at most `m⁻¹`. -/
lemma abs_smoothedIndicator_succ_sub_le {m : ℕ} (hm : 0 < m) (a b t : ℤ) :
    |smoothedIndicator m a b (t + 1) - smoothedIndicator m a b t| ≤ 1 / m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h := boxSum_succ_sub m (boxSum m (intervalIndicator a b)) t
  have h1 := boxSum_indicator_mem m a b (t + 1)
  have h2 := boxSum_indicator_mem m a b (t + 1 - m)
  unfold smoothedIndicator
  rw [← sub_div, h, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (m : ℝ) ^ 2)]
  have h3 : |boxSum m (intervalIndicator a b) (t + 1) -
      boxSum m (intervalIndicator a b) (t + 1 - m)| ≤ m := by
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  calc _ ≤ (m : ℝ) / (m : ℝ) ^ 2 := by gcongr
    _ = 1 / m := by field_simp

/-- The second differences of the smoothed indicator are at most `2 m⁻²`. -/
lemma abs_smoothedIndicator_second_diff_le {m : ℕ} (hm : 0 < m) (a b t : ℤ) :
    |smoothedIndicator m a b (t + 2) - 2 * smoothedIndicator m a b (t + 1) +
      smoothedIndicator m a b t| ≤ 2 / (m : ℝ) ^ 2 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set F := intervalIndicator a b with hF
  set g := boxSum m F with hg
  have E1 := boxSum_sub_of_eq m g (u := t + 1) (v := t + 2) (w := t + 2 - m) (by ring) (by ring)
  have E2 := boxSum_sub_of_eq m g (u := t) (v := t + 1) (w := t + 1 - m) (by ring) (by ring)
  have E3 := boxSum_sub_of_eq m F (u := t + 1) (v := t + 2) (w := t + 2 - m) (by ring) (by ring)
  have E4 := boxSum_sub_of_eq m F (u := t + 1 - m) (v := t + 2 - m) (w := t + 2 - m - m)
    (by ring) (by ring)
  have F1 := intervalIndicator_nonneg a b (t + 2)
  have F2 := intervalIndicator_nonneg a b (t + 2 - m)
  have F3 := intervalIndicator_nonneg a b (t + 2 - m - m)
  have G1 := intervalIndicator_le_one a b (t + 2)
  have G2 := intervalIndicator_le_one a b (t + 2 - m)
  have G3 := intervalIndicator_le_one a b (t + 2 - m - m)
  unfold smoothedIndicator
  have e : boxSum m g (t + 2) / (m : ℝ) ^ 2 - 2 * (boxSum m g (t + 1) / (m : ℝ) ^ 2) +
      boxSum m g t / (m : ℝ) ^ 2 =
      (boxSum m g (t + 2) - 2 * boxSum m g (t + 1) + boxSum m g t) / (m : ℝ) ^ 2 := by ring
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (m : ℝ) ^ 2)]
  gcongr
  rw [abs_le]
  constructor <;> linarith

/-- The smoothed indicator vanishes to the left of the interval. -/
lemma smoothedIndicator_eq_zero_of_lt {m : ℕ} {a b t : ℤ} (ht : t < a) :
    smoothedIndicator m a b t = 0 := by
  unfold smoothedIndicator
  rw [boxSum_eq_zero, zero_div]
  intro s hs
  apply boxSum_eq_zero
  intro s' hs'
  unfold intervalIndicator
  rw [if_neg]
  omega

/-- The smoothed indicator vanishes to the right of the interval, beyond the two box widths. -/
lemma smoothedIndicator_eq_zero_of_ge {m : ℕ} {a b t : ℤ} (ht : b + 2 * (m : ℤ) - 2 ≤ t) :
    smoothedIndicator m a b t = 0 := by
  unfold smoothedIndicator
  rw [boxSum_eq_zero, zero_div]
  intro s hs
  apply boxSum_eq_zero
  intro s' hs'
  unfold intervalIndicator
  rw [if_neg]
  omega

/-- The smoothed indicator equals one on the plateau where all the shifted copies of the interval
overlap. -/
lemma smoothedIndicator_eq_one {m : ℕ} (hm : 0 < m) {a b t : ℤ} (h1 : a + 2 * (m : ℤ) - 2 ≤ t)
    (h2 : t < b) : smoothedIndicator m a b t = 1 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have key : ∀ s ∈ Finset.range m, boxSum m (intervalIndicator a b) (t - s) = m := by
    intro s hs
    have hs' := Finset.mem_range.1 hs
    unfold boxSum
    rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ))]
    · simp
    intro s' hs''
    have hs3 := Finset.mem_range.1 hs''
    unfold intervalIndicator
    rw [if_pos]
    omega
  unfold smoothedIndicator
  unfold boxSum at *
  rw [Finset.sum_congr rfl key]
  simp
  field_simp

/-- The one-dimensional profile of the cutoff: for `n ≥ 2` a function `χ : ℤ → ℝ` with values in
`[0, 1]`, supported in `[3^{n-2}, 3^n - 3^{n-2}]`, with sum at least `3^n / 3` over
`{0, …, 3^n}`, increments at most `9 · 3^{-n}` and second differences at most `162 · 3^{-2n}`. -/
lemma exists_cutoff_ramp (n : ℕ) (hn : 2 ≤ n) : ∃ χ : ℤ → ℝ,
    (∀ t, 0 ≤ χ t ∧ χ t ≤ 1) ∧
    (∀ t, χ t ≠ 0 → (3 : ℤ) ^ (n - 2) ≤ t ∧ t + 3 ^ (n - 2) ≤ 3 ^ n) ∧
    (3 : ℝ) ^ n / 3 ≤ ∑ t ∈ Finset.Icc (0 : ℤ) (3 ^ n), χ t ∧
    (∀ t, |χ (t + 1) - χ t| ≤ 9 * ((3 : ℝ) ^ n)⁻¹) ∧
    (∀ t, |χ (t + 2) - 2 * χ (t + 1) + χ t| ≤ 162 * (((3 : ℝ) ^ n) ^ 2)⁻¹) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = 3 ^ k := ⟨_, rfl⟩
  have hM0 : 0 < M := by rw [hM]; positivity
  have hZ : (3 : ℤ) ^ (k + 2) = 9 * M := by rw [hM]; push_cast; ring
  have hR : (3 : ℝ) ^ (k + 2) = 9 * M := by rw [hM]; push_cast; ring
  have hZ' : (3 : ℤ) ^ (k + 2 - 2) = M := by rw [hM, Nat.add_sub_cancel]; push_cast; ring
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM0
  refine ⟨smoothedIndicator M M (6 * M), fun t => ⟨smoothedIndicator_nonneg _ _ _ _,
    smoothedIndicator_le_one _ _ _ _⟩, ?_, ?_, ?_, ?_⟩
  · intro t ht
    rw [hZ', hZ]
    by_contra hcon
    apply ht
    rcases not_and_or.1 hcon with h | h
    · exact smoothedIndicator_eq_zero_of_lt (by omega)
    · exact smoothedIndicator_eq_zero_of_ge (by omega)
  · calc (3 : ℝ) ^ (k + 2) / 3 = 3 * M := by rw [hR]; ring
      _ = ∑ _t ∈ Finset.Icc (3 * (M : ℤ)) (6 * M - 1), (1 : ℝ) := by
          rw [Finset.sum_const, Int.card_Icc]
          have : (6 * (M : ℤ) - 1 + 1 - 3 * M).toNat = 3 * M := by omega
          rw [this]
          simp
      _ = ∑ t ∈ Finset.Icc (3 * (M : ℤ)) (6 * M - 1), smoothedIndicator M M (6 * M) t := by
          refine Finset.sum_congr rfl fun t ht => ?_
          obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 ht
          exact (smoothedIndicator_eq_one hM0 (by omega) (by omega)).symm
      _ ≤ ∑ t ∈ Finset.Icc (0 : ℤ) (3 ^ (k + 2)), smoothedIndicator M M (6 * M) t := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun t _ _ =>
            smoothedIndicator_nonneg _ _ _ _
          intro t ht
          obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 ht
          exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
  · intro t
    refine (abs_smoothedIndicator_succ_sub_le hM0 _ _ t).trans (le_of_eq ?_)
    rw [hR]
    field_simp
  · intro t
    refine (abs_smoothedIndicator_second_diff_le hM0 _ _ t).trans (le_of_eq ?_)
    rw [hR]
    field_simp
    ring

/-- A product over the coordinates in which the `i`-th coordinate is shifted by `a`. -/
lemma prod_coord_shift_unit (f : ℤ → ℝ) (x : Site d) (i : Fin d) (a : ℤ) :
    ∏ k, f ((x + a • unit i) k) = f (x i + a) * ∏ k ∈ Finset.univ.erase i, f (x k) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  congr 1
  · simp [unit]
  · refine Finset.prod_congr rfl fun k hk => ?_
    have hki : k ≠ i := Finset.ne_of_mem_erase hk
    simp [unit, hki]

/-- A product over the coordinates in which the distinct coordinates `i` and `j` are shifted by
`a` and `b`. -/
lemma prod_coord_shift_unit_pair (f : ℤ → ℝ) (x : Site d) {i j : Fin d} (hij : i ≠ j) (a b : ℤ) :
    ∏ k, f ((x + a • unit i + b • unit j) k) =
      f (x i + a) * f (x j + b) * ∏ k ∈ (Finset.univ.erase i).erase j, f (x k) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase (Finset.univ.erase i) _
      (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩), mul_assoc]
  congr 2
  · simp [unit, hij]
  · simp [unit, hij.symm]
  · refine Finset.prod_congr rfl fun k hk => ?_
    have hkj : k ≠ j := Finset.ne_of_mem_erase hk
    have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
    simp [unit, hki, hkj]

/-- **The cutoff of the div–curl estimate**: there is
`C(d)` such that for every `n ≥ 2` there is `ψ ≥ 0`, bounded by `C`, vanishing within distance
`3^{n−2}` of the faces of `□_n = {0, …, 3^n}^d`, with `|∇ψ| ≤ C 3^{−n}`, second differences
`≤ C 3^{−2n}`, and average `1` over the vertices of `□_n` (a normalized product of smooth
one-dimensional ramps). -/
theorem exists_cubeCutoff :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∃ ψ : Site d → ℝ,
      (∀ x, 0 ≤ ψ x ∧ ψ x ≤ C) ∧
      (∀ x, ψ x ≠ 0 → ∀ i, (3 : ℤ) ^ (n - 2) ≤ x i ∧ x i + 3 ^ (n - 2) ≤ 3 ^ n) ∧
      (∀ x (i : Fin d), |ψ (x + unit i) - ψ x| ≤ C * ((3 : ℝ) ^ n)⁻¹) ∧
      (∀ x (i j : Fin d), |secondDiff ψ i j x| ≤ C * (((3 : ℝ) ^ n) ^ 2)⁻¹) ∧
      ((latticeCube (0 : Site d) (3 ^ n)).card : ℝ)⁻¹ * ∑ x ∈ latticeCube (0 : Site d) (3 ^ n),
        ψ x = 1 := by
  refine ⟨162 * 4 ^ d, by positivity, fun n hn => ?_⟩
  obtain ⟨χ, h01, hsupp, hsum, hd1, hd2⟩ := exists_cutoff_ramp n hn
  have hN9 : (9 : ℝ) ≤ 3 ^ n :=
    calc (9 : ℝ) = 3 ^ 2 := by norm_num
      _ ≤ 3 ^ n := pow_le_pow_right₀ (by norm_num) hn
  have hNpos : (0 : ℝ) < 3 ^ n := by positivity
  set N : ℝ := (3 : ℝ) ^ n with hN
  set S : ℝ := ∑ t ∈ Finset.Icc (0 : ℤ) (3 ^ n), χ t with hS
  have hSpos : 0 < S := by linarith
  have hq0 : 0 ≤ (N + 1) / S := by positivity
  have hq4 : (N + 1) / S ≤ 4 := by
    rw [div_le_iff₀ hSpos]
    linarith
  set h : ℝ := ((N + 1) / S) ^ d with hh
  have h0 : 0 ≤ h := pow_nonneg hq0 d
  have h4 : h ≤ 4 ^ d := pow_le_pow_left₀ hq0 hq4 d
  have hC : (0 : ℝ) ≤ 4 ^ d := by positivity
  have hP0 : ∀ (s : Finset (Fin d)) (x : Site d), 0 ≤ ∏ k ∈ s, χ (x k) :=
    fun s x => Finset.prod_nonneg fun k _ => (h01 _).1
  have hP1 : ∀ (s : Finset (Fin d)) (x : Site d), ∏ k ∈ s, χ (x k) ≤ 1 :=
    fun s x => Finset.prod_le_one (fun k _ => (h01 _).1) fun k _ => (h01 _).2
  have hhP : ∀ (s : Finset (Fin d)) (x : Site d), h * ∏ k ∈ s, χ (x k) ≤ 4 ^ d := fun s x =>
    (mul_le_mul h4 (hP1 s x) (hP0 s x) hC).trans_eq (mul_one _)
  have hu : 0 ≤ (4 : ℝ) ^ d * N⁻¹ := by positivity
  have hu2 : 0 ≤ (4 : ℝ) ^ d * (N ^ 2)⁻¹ := by positivity
  refine ⟨fun x => h * ∏ k, χ (x k), ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact ⟨mul_nonneg h0 (hP0 _ x), (hhP _ x).trans (by linarith)⟩
  · intro x hx i
    have hne : ∏ k, χ (x k) ≠ 0 := fun h' => hx (by simp [h'])
    exact hsupp _ (Finset.prod_ne_zero_iff.1 hne i (Finset.mem_univ i))
  · intro x i
    have e1 : ∏ k, χ ((x + unit i) k) = χ (x i + 1) * ∏ k ∈ Finset.univ.erase i, χ (x k) := by
      simpa using prod_coord_shift_unit χ x i 1
    have e0 : ∏ k, χ (x k) = χ (x i) * ∏ k ∈ Finset.univ.erase i, χ (x k) :=
      (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)).symm
    simp only [e1, e0]
    have hQ := hhP (Finset.univ.erase i) x
    have hQ0 := mul_nonneg h0 (hP0 (Finset.univ.erase i) x)
    set Q := ∏ k ∈ Finset.univ.erase i, χ (x k) with hQdef
    have e : h * (χ (x i + 1) * Q) - h * (χ (x i) * Q) = (h * Q) * (χ (x i + 1) - χ (x i)) := by
      ring
    rw [e, abs_mul, abs_of_nonneg hQ0]
    calc _ ≤ 4 ^ d * (9 * N⁻¹) := mul_le_mul hQ (hd1 _) (abs_nonneg _) hC
      _ ≤ _ := by nlinarith
  · intro x i j
    by_cases hij : i = j
    · subst hij
      have e2 : ∏ k, χ ((x + unit i + unit i) k) =
          χ (x i + 2) * ∏ k ∈ Finset.univ.erase i, χ (x k) := by
        have := prod_coord_shift_unit χ x i 2
        rwa [show x + (2 : ℤ) • unit i = x + unit i + unit i by rw [two_smul, add_assoc]] at this
      have e1 : ∏ k, χ ((x + unit i) k) = χ (x i + 1) * ∏ k ∈ Finset.univ.erase i, χ (x k) := by
        simpa using prod_coord_shift_unit χ x i 1
      have e0 : ∏ k, χ (x k) = χ (x i) * ∏ k ∈ Finset.univ.erase i, χ (x k) :=
        (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)).symm
      simp only [secondDiff, e2, e1, e0]
      have hQ := hhP (Finset.univ.erase i) x
      have hQ0 := mul_nonneg h0 (hP0 (Finset.univ.erase i) x)
      set Q := ∏ k ∈ Finset.univ.erase i, χ (x k) with hQdef
      have e : h * (χ (x i + 2) * Q) - h * (χ (x i + 1) * Q) - h * (χ (x i + 1) * Q) +
          h * (χ (x i) * Q) = (h * Q) * (χ (x i + 2) - 2 * χ (x i + 1) + χ (x i)) := by ring
      rw [e, abs_mul, abs_of_nonneg hQ0]
      calc _ ≤ 4 ^ d * (162 * (N ^ 2)⁻¹) := mul_le_mul hQ (hd2 _) (abs_nonneg _) hC
        _ ≤ _ := by nlinarith
    · have e11 : ∏ k, χ ((x + unit i + unit j) k) =
          χ (x i + 1) * χ (x j + 1) * ∏ k ∈ (Finset.univ.erase i).erase j, χ (x k) := by
        simpa using prod_coord_shift_unit_pair χ x hij 1 1
      have e10 : ∏ k, χ ((x + unit i) k) =
          χ (x i + 1) * χ (x j) * ∏ k ∈ (Finset.univ.erase i).erase j, χ (x k) := by
        simpa using prod_coord_shift_unit_pair χ x hij 1 0
      have e01 : ∏ k, χ ((x + unit j) k) =
          χ (x i) * χ (x j + 1) * ∏ k ∈ (Finset.univ.erase i).erase j, χ (x k) := by
        simpa using prod_coord_shift_unit_pair χ x hij 0 1
      have e00 : ∏ k, χ (x k) =
          χ (x i) * χ (x j) * ∏ k ∈ (Finset.univ.erase i).erase j, χ (x k) := by
        simpa using prod_coord_shift_unit_pair χ x hij 0 0
      simp only [secondDiff, e11, e10, e01, e00]
      have hQ := hhP ((Finset.univ.erase i).erase j) x
      have hQ0 := mul_nonneg h0 (hP0 ((Finset.univ.erase i).erase j) x)
      set Q := ∏ k ∈ (Finset.univ.erase i).erase j, χ (x k) with hQdef
      have e : h * (χ (x i + 1) * χ (x j + 1) * Q) - h * (χ (x i + 1) * χ (x j) * Q) -
          h * (χ (x i) * χ (x j + 1) * Q) + h * (χ (x i) * χ (x j) * Q) =
          (h * Q) * (χ (x i + 1) - χ (x i)) * (χ (x j + 1) - χ (x j)) := by ring
      rw [e, abs_mul, abs_mul, abs_of_nonneg hQ0]
      have hN2 : (N ^ 2)⁻¹ = N⁻¹ * N⁻¹ := by rw [← mul_inv, sq]
      calc _ ≤ 4 ^ d * (9 * N⁻¹) * (9 * N⁻¹) :=
            mul_le_mul (mul_le_mul hQ (hd1 _) (abs_nonneg _) hC) (hd1 _) (abs_nonneg _)
              (by positivity)
        _ ≤ _ := by rw [hN2]; nlinarith [mul_nonneg hu (inv_nonneg.2 hNpos.le)]
  · have hcard : ((latticeCube (0 : Site d) (3 ^ n)).card : ℝ) = (N + 1) ^ d := by
      rw [latticeCube, card_qbox]
      push_cast
      rfl
    have hsumeq : ∑ x ∈ latticeCube (0 : Site d) (3 ^ n), h * ∏ k, χ (x k) = h * S ^ d := by
      rw [latticeCube, qbox, Finset.sum_image (fun a _ b _ hab => by simpa using hab)]
      simp only [zero_add]
      rw [← Finset.mul_sum,
        ← Finset.prod_univ_sum (fun _ : Fin d => Finset.Icc (0 : ℤ) ((3 ^ n : ℕ) : ℤ))
          (fun _ j => χ j)]
      simp [hS]
    have hhS : h * S ^ d = (N + 1) ^ d := by
      rw [hh, ← mul_pow, div_mul_cancel₀ _ hSpos.ne']
    rw [hcard, hsumeq, hhS]
    exact inv_mul_cancel₀ (by positivity)

end LatticeHC

end
