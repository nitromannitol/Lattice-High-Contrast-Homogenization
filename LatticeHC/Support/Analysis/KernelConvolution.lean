import LatticeProb.Walk.Ball

/-!
# The convolution of two lattice gradient kernels

For `d ≥ 3`, `Σ_z (1 + |z - x|)^{1-d} (1 + |z - y|)^{1-d} ≤ C_d (1 + |x - y|)^{2-d}`. With the
gradient bound `(e:reference-kernel)` this gives
`Σ_e |∇G₀(· - x)(e) ∇G₀(· - y)(e)| ≤ C_d (1 + |x - y|)^{2-d}` (the proof of `p:Green-forms`, and
Step 3 of the proof of `e:general-dirichlet` and `e:general-bracket`).

The proof splits the sum over `z` at distance `r/2` from `x` and from `y`, where `r = |x - y|`. It
uses two lattice sums: `Σ_{|w| ≤ ρ} (1 + |w|)^{1-d} ≤ C ρ` for `ρ ≥ 1`, and
`Σ_{|w| ≥ ρ} (1 + |w|)^{2-2d} ≤ C (1 + ρ)^{2-d}`.
-/

namespace LatticeHC

open LatticeProb

variable {d : ℕ}

/-- The Euclidean norm of a lattice site is the norm of its image in `EuclideanSpace ℝ (Fin d)`. -/
private theorem euclidNorm_eq_norm (w : Site d) :
    euclidNorm w = ‖(WithLp.toLp 2 (fun i => ((w i : ℤ) : ℝ)) : EuclideanSpace ℝ (Fin d))‖ := by
  rw [EuclideanSpace.norm_eq]
  simp [euclidNorm, Real.norm_eq_abs, sq_abs]

/-- The triangle inequality for the Euclidean norm of lattice sites. -/
private theorem euclidNorm_add_le (u v : Site d) :
    euclidNorm (u + v) ≤ euclidNorm u + euclidNorm v := by
  rw [euclidNorm_eq_norm, euclidNorm_eq_norm, euclidNorm_eq_norm]
  have h : (WithLp.toLp 2 (fun i => (((u + v) i : ℤ) : ℝ)) : EuclideanSpace ℝ (Fin d))
      = WithLp.toLp 2 (fun i => ((u i : ℤ) : ℝ)) + WithLp.toLp 2 (fun i => ((v i : ℤ) : ℝ)) := by
    ext i
    simp
  rw [h]
  exact norm_add_le _ _

/-- The Euclidean norm of a lattice site is invariant under negation. -/
private theorem euclidNorm_neg (w : Site d) : euclidNorm (-w) = euclidNorm w := by
  unfold euclidNorm
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.neg_apply, Int.cast_neg, neg_sq]

/-- The triangle inequality in the form `|u - w| ≤ |u - v| + |v - w|`. -/
private theorem euclidNorm_sub_le (u v w : Site d) :
    euclidNorm (u - w) ≤ euclidNorm (u - v) + euclidNorm (v - w) := by
  have h := euclidNorm_add_le (u - v) (v - w)
  rwa [sub_add_sub_cancel] at h

/-- The Euclidean distance is symmetric. -/
private theorem euclidNorm_sub_comm (u v : Site d) : euclidNorm (u - v) = euclidNorm (v - u) := by
  rw [← euclidNorm_neg, neg_sub]

/-- A finite set of sites in the annulus `t ≤ |w| ≤ 2 t` carries at most `4 ^ d (1 + t) ^ (d + e)`
of the weight `(1 + |w|) ^ e`, for an exponent `e ≤ 0`. -/
private theorem sum_rpow_annulus_le {t e : ℝ} (ht : 0 ≤ t) (he : e ≤ 0) (V : Finset (Site d))
    (hV : ∀ w ∈ V, t ≤ euclidNorm w ∧ euclidNorm w ≤ 2 * t) :
    ∑ w ∈ V, (1 + euclidNorm w) ^ e ≤ 4 ^ d * (1 + t) ^ ((d : ℝ) + e) := by
  have hcard : (V.card : ℝ) ≤ (4 * (1 + t)) ^ d := by
    have hsub : V ⊆ ballFinset d (2 * t) := fun w hw => mem_ballFinset_iff.mpr (hV w hw).2
    calc (V.card : ℝ) ≤ ((ballFinset d (2 * t)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ (2 * (2 * t) + 1) ^ d := card_ballFinset_le d (by positivity)
      _ ≤ (4 * (1 + t)) ^ d := by
          gcongr
          linarith
  calc ∑ w ∈ V, (1 + euclidNorm w) ^ e ≤ ∑ _w ∈ V, (1 + t) ^ e :=
        Finset.sum_le_sum fun w hw =>
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [(hV w hw).1]) he
    _ = V.card * (1 + t) ^ e := by simp
    _ ≤ (4 * (1 + t)) ^ d * (1 + t) ^ e := by
        gcongr
    _ = 4 ^ d * (1 + t) ^ ((d : ℝ) + e) := by
        rw [mul_pow, Real.rpow_add (by positivity), Real.rpow_natCast]
        ring

/-- The weights `(1 + |w|) ^ (1 - d)` over sites in the ball of radius `t ≤ 2 ^ n` sum to at most
`3 * 4 ^ d * (1 + t)`. -/
private theorem sum_rpow_ball_le_of_le_two_pow (hd : 1 ≤ d) (n : ℕ) :
    ∀ t : ℝ, 0 ≤ t → t ≤ 2 ^ n → ∀ V : Finset (Site d), (∀ w ∈ V, euclidNorm w ≤ t) →
      ∑ w ∈ V, (1 + euclidNorm w) ^ (1 - (d : ℝ)) ≤ 3 * 4 ^ d * (1 + t) := by
  have hexp : (1 : ℝ) - d ≤ 0 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hbase : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ V : Finset (Site d), (∀ w ∈ V, euclidNorm w ≤ t) →
      ∑ w ∈ V, (1 + euclidNorm w) ^ (1 - (d : ℝ)) ≤ 3 * 4 ^ d * (1 + t) := by
    intro t ht ht1 V hV
    have hcard : (V.card : ℝ) ≤ 3 ^ d := by
      have hsub : V ⊆ ballFinset d 1 := fun w hw =>
        mem_ballFinset_iff.mpr ((hV w hw).trans ht1)
      calc (V.card : ℝ) ≤ ((ballFinset d 1).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub
        _ ≤ (2 * 1 + 1) ^ d := card_ballFinset_le d zero_le_one
        _ = 3 ^ d := by norm_num
    calc ∑ w ∈ V, (1 + euclidNorm w) ^ (1 - (d : ℝ)) ≤ ∑ _w ∈ V, (1 : ℝ) :=
          Finset.sum_le_sum fun w _ =>
            Real.rpow_le_one_of_one_le_of_nonpos (by linarith [euclidNorm_nonneg w]) hexp
      _ = V.card := by simp
      _ ≤ 3 ^ d := hcard
      _ ≤ 4 ^ d := by gcongr; norm_num
      _ ≤ 3 * 4 ^ d * (1 + t) := by
          have : (0 : ℝ) < 4 ^ d := by positivity
          nlinarith
  induction n with
  | zero =>
    intro t ht ht1 V hV
    exact hbase t ht (by simpa using ht1) V hV
  | succ n ih =>
    intro t ht ht2 V hV
    by_cases ht1 : t ≤ 1
    · exact hbase t ht ht1 V hV
    · have ht1 := not_le.mp ht1
      have hsplit := Finset.sum_filter_add_sum_filter_not V (fun w => euclidNorm w ≤ t / 2)
        (fun w => (1 + euclidNorm w) ^ (1 - (d : ℝ)))
      have h1 : ∑ w ∈ V.filter (fun w => euclidNorm w ≤ t / 2),
          (1 + euclidNorm w) ^ (1 - (d : ℝ)) ≤ 3 * 4 ^ d * (1 + t / 2) :=
        ih (t / 2) (by positivity) (by rw [pow_succ] at ht2; linarith) _
          fun w hw => (Finset.mem_filter.mp hw).2
      have h2 : ∑ w ∈ V.filter (fun w => ¬ euclidNorm w ≤ t / 2),
          (1 + euclidNorm w) ^ (1 - (d : ℝ)) ≤ 4 ^ d * (1 + t / 2) := by
        have := sum_rpow_annulus_le (d := d) (t := t / 2) (e := 1 - (d : ℝ)) (by positivity)
          hexp (V.filter (fun w => ¬ euclidNorm w ≤ t / 2)) (fun w hw => by
            have hw' := Finset.mem_filter.mp hw
            exact ⟨(not_le.mp hw'.2).le, by linarith [hV w hw'.1]⟩)
        rwa [show (d : ℝ) + (1 - (d : ℝ)) = 1 by ring, Real.rpow_one] at this
      have h4 : (0 : ℝ) < 4 ^ d := by positivity
      nlinarith

/-- The sum of `(1 + |w|) ^ (1 - d)` over a finite set of sites in the ball of radius `ρ ≥ 0` is at
most `3 * 4 ^ d * (1 + ρ)`. -/
private theorem sum_rpow_ball_le (hd : 1 ≤ d) {ρ : ℝ} (hρ : 0 ≤ ρ) (V : Finset (Site d))
    (hV : ∀ w ∈ V, euclidNorm w ≤ ρ) :
    ∑ w ∈ V, (1 + euclidNorm w) ^ (1 - (d : ℝ)) ≤ 3 * 4 ^ d * (1 + ρ) := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ρ (one_lt_two : (1 : ℝ) < 2)
  exact sum_rpow_ball_le_of_le_two_pow hd n ρ hρ hn.le V hV

/-- Doubling the radius `t ≥ 1` multiplies `(1 + t) ^ (2 - d)` by at most `2 / 3`, for `d ≥ 3`. -/
private theorem rpow_two_mul_le (hd : 3 ≤ d) {t : ℝ} (ht : 1 ≤ t) :
    (1 + 2 * t) ^ (2 - (d : ℝ)) ≤ 2 / 3 * (1 + t) ^ (2 - (d : ℝ)) := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (3 / 2 : ℝ) * (1 + t) ≤ 1 + 2 * t := by linarith
  calc (1 + 2 * t) ^ (2 - (d : ℝ)) ≤ ((3 / 2 : ℝ) * (1 + t)) ^ (2 - (d : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
    _ = (3 / 2 : ℝ) ^ (2 - (d : ℝ)) * (1 + t) ^ (2 - (d : ℝ)) :=
        Real.mul_rpow (by norm_num) (by positivity)
    _ ≤ 2 / 3 * (1 + t) ^ (2 - (d : ℝ)) := by
        gcongr
        calc (3 / 2 : ℝ) ^ (2 - (d : ℝ)) ≤ (3 / 2 : ℝ) ^ (-1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 2 / 3 := by
              rw [Real.rpow_neg_one]
              norm_num

/-- The weights `(1 + |w|) ^ (2 - 2 d)` over sites with `ρ ≤ |w| ≤ 2 ^ n ρ` sum to at most a
telescoping expression in `(1 + 2 ^ n ρ) ^ (2 - d)`. -/
private theorem sum_rpow_tail_le_of_le_two_pow_mul (hd : 3 ≤ d) {ρ : ℝ} (hρ : 1 ≤ ρ) (n : ℕ) :
    ∀ V : Finset (Site d), (∀ w ∈ V, ρ ≤ euclidNorm w ∧ euclidNorm w ≤ 2 ^ n * ρ) →
      ∑ w ∈ V, (1 + euclidNorm w) ^ (2 - 2 * (d : ℝ)) ≤
        3 * 4 ^ d * ((1 + ρ) ^ (2 - (d : ℝ)) - (1 + 2 ^ n * ρ) ^ (2 - (d : ℝ)))
          + 4 ^ d * (1 + ρ) ^ (2 - (d : ℝ)) := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hexp : 2 - 2 * (d : ℝ) ≤ 0 := by linarith
  induction n with
  | zero =>
    intro V hV
    have h := sum_rpow_annulus_le (d := d) (t := ρ) (e := 2 - 2 * (d : ℝ)) (by linarith) hexp V
      (fun w hw => ⟨(hV w hw).1, by
        have := (hV w hw).2
        simp only [pow_zero, one_mul] at this
        linarith⟩)
    simp only [pow_zero, one_mul, sub_self, mul_zero, zero_add]
    rwa [show (d : ℝ) + (2 - 2 * (d : ℝ)) = 2 - d by ring] at h
  | succ n ih =>
    intro V hV
    have ht1 : 1 ≤ 2 ^ n * ρ := by
      have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      nlinarith
    have hsplit := Finset.sum_filter_add_sum_filter_not V (fun w => euclidNorm w ≤ 2 ^ n * ρ)
      (fun w => (1 + euclidNorm w) ^ (2 - 2 * (d : ℝ)))
    have h1 := ih (V.filter (fun w => euclidNorm w ≤ 2 ^ n * ρ)) (fun w hw =>
      ⟨(hV w (Finset.mem_filter.mp hw).1).1, (Finset.mem_filter.mp hw).2⟩)
    have h2 : ∑ w ∈ V.filter (fun w => ¬ euclidNorm w ≤ 2 ^ n * ρ),
        (1 + euclidNorm w) ^ (2 - 2 * (d : ℝ)) ≤ 4 ^ d * (1 + 2 ^ n * ρ) ^ (2 - (d : ℝ)) := by
      have h := sum_rpow_annulus_le (d := d) (t := 2 ^ n * ρ) (e := 2 - 2 * (d : ℝ))
        (by linarith) hexp (V.filter (fun w => ¬ euclidNorm w ≤ 2 ^ n * ρ)) (fun w hw => by
          have hw' := Finset.mem_filter.mp hw
          refine ⟨(not_le.mp hw'.2).le, ?_⟩
          have := (hV w hw'.1).2
          rw [pow_succ] at this
          linarith)
      rwa [show (d : ℝ) + (2 - 2 * (d : ℝ)) = 2 - d by ring] at h
    have h3 := mul_le_mul_of_nonneg_left (rpow_two_mul_le hd ht1)
      (by positivity : (0 : ℝ) ≤ 3 * 4 ^ d)
    have e : (2 : ℝ) ^ (n + 1) * ρ = 2 * (2 ^ n * ρ) := by ring
    rw [e]
    linarith

/-- The weights `(1 + |w|) ^ (2 - 2 d)` over a finite set of sites outside the ball of radius
`ρ ≥ 1` sum to at most `4 * 4 ^ d * (1 + ρ) ^ (2 - d)`. -/
private theorem sum_rpow_tail_le (hd : 3 ≤ d) {ρ : ℝ} (hρ : 1 ≤ ρ) (V : Finset (Site d))
    (hV : ∀ w ∈ V, ρ ≤ euclidNorm w) :
    ∑ w ∈ V, (1 + euclidNorm w) ^ (2 - 2 * (d : ℝ)) ≤ 4 * 4 ^ d * (1 + ρ) ^ (2 - (d : ℝ)) := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((∑ w ∈ V, euclidNorm w) / ρ)
    (one_lt_two : (1 : ℝ) < 2)
  have hbound : ∀ w ∈ V, euclidNorm w ≤ 2 ^ n * ρ := by
    intro w hw
    have h1 : euclidNorm w ≤ ∑ v ∈ V, euclidNorm v :=
      Finset.single_le_sum (f := fun v => euclidNorm v) (fun v _ => euclidNorm_nonneg v) hw
    rw [div_lt_iff₀ (by linarith)] at hn
    linarith
  have h := sum_rpow_tail_le_of_le_two_pow_mul hd hρ n V (fun w hw => ⟨hV w hw, hbound w hw⟩)
  have hnn : 0 ≤ 3 * 4 ^ d * (1 + 2 ^ n * ρ) ^ (2 - (d : ℝ)) :=
    mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)
  linarith

/-- Translating a sum over a finite set of sites by its centre. -/
private theorem sum_translate (S : Finset (Site d)) (c : Site d) (f : Site d → ℝ) :
    ∑ z ∈ S, f (z - c) = ∑ w ∈ S.image (fun z => z - c), f w :=
  (Finset.sum_image (f := f) (fun _ _ _ _ hab => sub_left_injective hab)).symm

/-- The weight `(1 + |w|) ^ (2 - 2 d)` is summable over the lattice for `d ≥ 3`. -/
private theorem summable_rpow_two_sub_two_mul (hd : 3 ≤ d) :
    Summable fun w : Site d => (1 + euclidNorm w) ^ (2 - 2 * (d : ℝ)) := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have h := summable_one_add_euclidNorm_rpow d (p := 2 * (d : ℝ) - 2) (by linarith)
  refine h.congr fun z => ?_
  rw [show -(2 * (d : ℝ) - 2) = 2 - 2 * (d : ℝ) by ring]

/-- The square of the kernel `(1 + |w|) ^ (1 - d)` is `(1 + |w|) ^ (2 - 2 d)`. -/
private theorem rpow_one_sub_mul_self (w : Site d) :
    (1 + euclidNorm w) ^ (1 - (d : ℝ)) * (1 + euclidNorm w) ^ (1 - (d : ℝ))
      = (1 + euclidNorm w) ^ (2 - 2 * (d : ℝ)) := by
  rw [← Real.rpow_add (by linarith [euclidNorm_nonneg w])]
  ring_nf

/-- Each partial sum of the convolution is at most twice the total mass of `(1 + |w|) ^ (2 - 2 d)`,
so the convolution is bounded when the centres are close. -/
private theorem sum_le_two_tsum (hd : 3 ≤ d) (x y : Site d) (u : Finset (Site d)) :
    ∑ z ∈ u, (1 + euclidNorm (z - x)) ^ (1 - (d : ℝ)) * (1 + euclidNorm (z - y)) ^ (1 - (d : ℝ))
      ≤ 2 * ∑' w : Site d, (1 + euclidNorm w) ^ (2 - 2 * (d : ℝ)) := by
  have hs := summable_rpow_two_sub_two_mul hd
  have hnn : ∀ w : Site d, 0 ≤ (1 + euclidNorm w) ^ (2 - 2 * (d : ℝ)) := fun w =>
    Real.rpow_nonneg (by linarith [euclidNorm_nonneg w]) _
  have hx : ∑ z ∈ u, (1 + euclidNorm (z - x)) ^ (2 - 2 * (d : ℝ))
      ≤ ∑' w : Site d, (1 + euclidNorm w) ^ (2 - 2 * (d : ℝ)) := by
    rw [sum_translate u x (fun w => (1 + euclidNorm w) ^ (2 - 2 * (d : ℝ)))]
    exact hs.sum_le_tsum _ fun w _ => hnn w
  have hy : ∑ z ∈ u, (1 + euclidNorm (z - y)) ^ (2 - 2 * (d : ℝ))
      ≤ ∑' w : Site d, (1 + euclidNorm w) ^ (2 - 2 * (d : ℝ)) := by
    rw [sum_translate u y (fun w => (1 + euclidNorm w) ^ (2 - 2 * (d : ℝ)))]
    exact hs.sum_le_tsum _ fun w _ => hnn w
  calc ∑ z ∈ u, (1 + euclidNorm (z - x)) ^ (1 - (d : ℝ)) * (1 + euclidNorm (z - y)) ^ (1 - (d : ℝ))
      ≤ ∑ z ∈ u, ((1 + euclidNorm (z - x)) ^ (2 - 2 * (d : ℝ))
          + (1 + euclidNorm (z - y)) ^ (2 - 2 * (d : ℝ))) := by
        refine Finset.sum_le_sum fun z _ => ?_
        rw [← rpow_one_sub_mul_self, ← rpow_one_sub_mul_self]
        nlinarith [sq_nonneg ((1 + euclidNorm (z - x)) ^ (1 - (d : ℝ))
          - (1 + euclidNorm (z - y)) ^ (1 - (d : ℝ))),
          Real.rpow_nonneg
            (by linarith [euclidNorm_nonneg (z - x)] : (0 : ℝ) ≤ 1 + euclidNorm (z - x))
            (1 - (d : ℝ)),
          Real.rpow_nonneg
            (by linarith [euclidNorm_nonneg (z - y)] : (0 : ℝ) ≤ 1 + euclidNorm (z - y))
            (1 - (d : ℝ))]
    _ = ∑ z ∈ u, (1 + euclidNorm (z - x)) ^ (2 - 2 * (d : ℝ))
          + ∑ z ∈ u, (1 + euclidNorm (z - y)) ^ (2 - 2 * (d : ℝ)) := Finset.sum_add_distrib
    _ ≤ 2 * ∑' w : Site d, (1 + euclidNorm w) ^ (2 - 2 * (d : ℝ)) := by linarith

/-- The part of the convolution sum within distance `ρ` of the centre `c` is at most
`3 * 4 ^ d * (1 + ρ) ^ (2 - d)` when the other centre `e` is at distance at least `2 ρ`. -/
private theorem sum_near_le (hd : 3 ≤ d) {ρ : ℝ} (hρ : 1 ≤ ρ) {c e : Site d}
    (hce : 2 * ρ ≤ euclidNorm (c - e)) (u : Finset (Site d)) :
    ∑ z ∈ u.filter (fun z => euclidNorm (z - c) < ρ),
      (1 + euclidNorm (z - c)) ^ (1 - (d : ℝ)) * (1 + euclidNorm (z - e)) ^ (1 - (d : ℝ))
      ≤ 3 * 4 ^ d * (1 + ρ) ^ (2 - (d : ℝ)) := by
  have hd1 : 1 ≤ d := by omega
  have hpos : 0 < 1 + ρ := by linarith
  have hexp : (1 : ℝ) - d ≤ 0 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    linarith
  have hterm : ∀ z ∈ u.filter (fun z => euclidNorm (z - c) < ρ),
      (1 + euclidNorm (z - c)) ^ (1 - (d : ℝ)) * (1 + euclidNorm (z - e)) ^ (1 - (d : ℝ))
        ≤ (1 + euclidNorm (z - c)) ^ (1 - (d : ℝ)) * (1 + ρ) ^ (1 - (d : ℝ)) := by
    intro z hz
    have hz' := (Finset.mem_filter.mp hz).2
    have h1 : ρ ≤ euclidNorm (z - e) := by
      have := euclidNorm_sub_le c z e
      rw [euclidNorm_sub_comm c z] at this
      linarith
    have h2 : (1 + euclidNorm (z - e)) ^ (1 - (d : ℝ)) ≤ (1 + ρ) ^ (1 - (d : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hpos (by linarith) hexp
    exact mul_le_mul_of_nonneg_left h2
      (Real.rpow_nonneg (by linarith [euclidNorm_nonneg (z - c)]) _)
  have hball : ∑ z ∈ u.filter (fun z => euclidNorm (z - c) < ρ),
      (1 + euclidNorm (z - c)) ^ (1 - (d : ℝ)) ≤ 3 * 4 ^ d * (1 + ρ) := by
    rw [sum_translate _ c (fun w => (1 + euclidNorm w) ^ (1 - (d : ℝ)))]
    refine sum_rpow_ball_le hd1 (by linarith) _ fun w hw => ?_
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
    exact (Finset.mem_filter.mp hz).2.le
  have hmul : (1 + ρ) * (1 + ρ) ^ (1 - (d : ℝ)) = (1 + ρ) ^ (2 - (d : ℝ)) := by
    rw [show (2 - (d : ℝ)) = 1 + (1 - (d : ℝ)) by ring, Real.rpow_add hpos, Real.rpow_one]
  calc ∑ z ∈ u.filter (fun z => euclidNorm (z - c) < ρ),
        (1 + euclidNorm (z - c)) ^ (1 - (d : ℝ)) * (1 + euclidNorm (z - e)) ^ (1 - (d : ℝ))
      ≤ ∑ z ∈ u.filter (fun z => euclidNorm (z - c) < ρ),
        (1 + euclidNorm (z - c)) ^ (1 - (d : ℝ)) * (1 + ρ) ^ (1 - (d : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = (∑ z ∈ u.filter (fun z => euclidNorm (z - c) < ρ),
        (1 + euclidNorm (z - c)) ^ (1 - (d : ℝ))) * (1 + ρ) ^ (1 - (d : ℝ)) := by
        rw [Finset.sum_mul]
    _ ≤ 3 * 4 ^ d * (1 + ρ) * (1 + ρ) ^ (1 - (d : ℝ)) :=
        mul_le_mul_of_nonneg_right hball (Real.rpow_nonneg hpos.le _)
    _ = 3 * 4 ^ d * (1 + ρ) ^ (2 - (d : ℝ)) := by rw [mul_assoc, hmul]

/-- The part of the convolution sum at distance at least `ρ` from both centres, which are at
distance `2 ρ` from each other, is at most `(1/3) ^ (1 - d) * (4 * 4 ^ d) * (1 + ρ) ^ (2 - d)`. -/
private theorem sum_far_le (hd : 3 ≤ d) {ρ : ℝ} (hρ : 1 ≤ ρ) {x y : Site d}
    (hxy : euclidNorm (x - y) = 2 * ρ) (u : Finset (Site d)) :
    ∑ z ∈ u.filter (fun z => ρ ≤ euclidNorm (z - x) ∧ ρ ≤ euclidNorm (z - y)),
      (1 + euclidNorm (z - x)) ^ (1 - (d : ℝ)) * (1 + euclidNorm (z - y)) ^ (1 - (d : ℝ))
      ≤ (1 / 3 : ℝ) ^ (1 - (d : ℝ)) * (4 * 4 ^ d * (1 + ρ) ^ (2 - (d : ℝ))) := by
  have hexp : (1 : ℝ) - d ≤ 0 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hterm : ∀ z ∈ u.filter (fun z => ρ ≤ euclidNorm (z - x) ∧ ρ ≤ euclidNorm (z - y)),
      (1 + euclidNorm (z - x)) ^ (1 - (d : ℝ)) * (1 + euclidNorm (z - y)) ^ (1 - (d : ℝ))
        ≤ (1 / 3 : ℝ) ^ (1 - (d : ℝ)) * (1 + euclidNorm (z - x)) ^ (2 - 2 * (d : ℝ)) := by
    intro z hz
    have hz' := (Finset.mem_filter.mp hz).2
    have h1 : euclidNorm (z - x) ≤ 3 * euclidNorm (z - y) := by
      have := euclidNorm_sub_le z y x
      rw [euclidNorm_sub_comm y x] at this
      linarith [hz'.2]
    have hpx : 0 < 1 + euclidNorm (z - x) := by linarith [euclidNorm_nonneg (z - x)]
    have hpy : 0 < 1 + euclidNorm (z - y) := by linarith [euclidNorm_nonneg (z - y)]
    have h2 : (1 + euclidNorm (z - y)) ^ (1 - (d : ℝ))
        ≤ (1 / 3 : ℝ) ^ (1 - (d : ℝ)) * (1 + euclidNorm (z - x)) ^ (1 - (d : ℝ)) := by
      rw [← Real.mul_rpow (by norm_num) hpx.le, mul_comm]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) hexp
    calc (1 + euclidNorm (z - x)) ^ (1 - (d : ℝ)) * (1 + euclidNorm (z - y)) ^ (1 - (d : ℝ))
        ≤ (1 + euclidNorm (z - x)) ^ (1 - (d : ℝ))
          * ((1 / 3 : ℝ) ^ (1 - (d : ℝ)) * (1 + euclidNorm (z - x)) ^ (1 - (d : ℝ))) :=
          mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hpx.le _)
      _ = (1 / 3 : ℝ) ^ (1 - (d : ℝ))
          * ((1 + euclidNorm (z - x)) ^ (1 - (d : ℝ))
            * (1 + euclidNorm (z - x)) ^ (1 - (d : ℝ))) := by
          ring
      _ = (1 / 3 : ℝ) ^ (1 - (d : ℝ)) * (1 + euclidNorm (z - x)) ^ (2 - 2 * (d : ℝ)) := by
          rw [rpow_one_sub_mul_self]
  have htail : ∑ z ∈ u.filter (fun z => ρ ≤ euclidNorm (z - x) ∧ ρ ≤ euclidNorm (z - y)),
      (1 + euclidNorm (z - x)) ^ (2 - 2 * (d : ℝ)) ≤ 4 * 4 ^ d * (1 + ρ) ^ (2 - (d : ℝ)) := by
    rw [sum_translate _ x (fun w => (1 + euclidNorm w) ^ (2 - 2 * (d : ℝ)))]
    refine sum_rpow_tail_le hd hρ _ fun w hw => ?_
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
    exact (Finset.mem_filter.mp hz).2.1
  calc ∑ z ∈ u.filter (fun z => ρ ≤ euclidNorm (z - x) ∧ ρ ≤ euclidNorm (z - y)),
        (1 + euclidNorm (z - x)) ^ (1 - (d : ℝ)) * (1 + euclidNorm (z - y)) ^ (1 - (d : ℝ))
      ≤ ∑ z ∈ u.filter (fun z => ρ ≤ euclidNorm (z - x) ∧ ρ ≤ euclidNorm (z - y)),
        (1 / 3 : ℝ) ^ (1 - (d : ℝ)) * (1 + euclidNorm (z - x)) ^ (2 - 2 * (d : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = (1 / 3 : ℝ) ^ (1 - (d : ℝ)) * ∑ z ∈ u.filter
          (fun z => ρ ≤ euclidNorm (z - x) ∧ ρ ≤ euclidNorm (z - y)),
        (1 + euclidNorm (z - x)) ^ (2 - 2 * (d : ℝ)) := by
        rw [Finset.mul_sum]
    _ ≤ (1 / 3 : ℝ) ^ (1 - (d : ℝ)) * (4 * 4 ^ d * (1 + ρ) ^ (2 - (d : ℝ))) :=
        mul_le_mul_of_nonneg_left htail (Real.rpow_nonneg (by norm_num) _)

/-- Every partial sum of the convolution of two gradient kernels is at most
`C_d (1 + |x - y|) ^ (2 - d)`. -/
private theorem exists_finset_sum_le (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x y : Site d) (u : Finset (Site d)),
      ∑ z ∈ u, (1 + euclidNorm (z - x)) ^ (1 - (d : ℝ)) * (1 + euclidNorm (z - y)) ^ (1 - (d : ℝ))
        ≤ C * (1 + euclidNorm (x - y)) ^ (2 - (d : ℝ)) := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hq : 2 - (d : ℝ) ≤ 0 := by linarith
  have hT : 0 ≤ ∑' w : Site d, (1 + euclidNorm w) ^ (2 - 2 * (d : ℝ)) :=
    tsum_nonneg fun w => Real.rpow_nonneg (by linarith [euclidNorm_nonneg w]) _
  have hM : 0 < (1 / 3 : ℝ) ^ (1 - (d : ℝ)) := by positivity
  have hL : 0 < (1 / 2 : ℝ) ^ (2 - (d : ℝ)) := by positivity
  have h3 : 0 < (3 : ℝ) ^ (2 - (d : ℝ)) := by positivity
  refine ⟨(2 * (3 * 4 ^ d) + (1 / 3 : ℝ) ^ (1 - (d : ℝ)) * (4 * 4 ^ d))
      * (1 / 2 : ℝ) ^ (2 - (d : ℝ))
      + 2 * (∑' w : Site d, (1 + euclidNorm w) ^ (2 - 2 * (d : ℝ))) / (3 : ℝ) ^ (2 - (d : ℝ))
      + 1, by positivity, fun x y u => ?_⟩
  have hr0 : 0 ≤ euclidNorm (x - y) := euclidNorm_nonneg _
  have hpos : 0 < 1 + euclidNorm (x - y) := by linarith
  have hpow : 0 ≤ (1 + euclidNorm (x - y)) ^ (2 - (d : ℝ)) := Real.rpow_nonneg hpos.le _
  have hA : 0 ≤ (2 * (3 * 4 ^ d) + (1 / 3 : ℝ) ^ (1 - (d : ℝ)) * (4 * 4 ^ d))
      * (1 / 2 : ℝ) ^ (2 - (d : ℝ)) := by positivity
  have hB : 0 ≤ 2 * (∑' w : Site d, (1 + euclidNorm w) ^ (2 - 2 * (d : ℝ)))
      / (3 : ℝ) ^ (2 - (d : ℝ)) := by positivity
  by_cases hr : euclidNorm (x - y) < 2
  · have hsmall := sum_le_two_tsum hd x y u
    have h1 : (3 : ℝ) ^ (2 - (d : ℝ)) ≤ (1 + euclidNorm (x - y)) ^ (2 - (d : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hpos (by linarith) hq
    have h2 : 2 * (∑' w : Site d, (1 + euclidNorm w) ^ (2 - 2 * (d : ℝ)))
        ≤ 2 * (∑' w : Site d, (1 + euclidNorm w) ^ (2 - 2 * (d : ℝ))) / (3 : ℝ) ^ (2 - (d : ℝ))
          * (1 + euclidNorm (x - y)) ^ (2 - (d : ℝ)) := by
      calc 2 * (∑' w : Site d, (1 + euclidNorm w) ^ (2 - 2 * (d : ℝ)))
          = 2 * (∑' w : Site d, (1 + euclidNorm w) ^ (2 - 2 * (d : ℝ)))
            / (3 : ℝ) ^ (2 - (d : ℝ)) * (3 : ℝ) ^ (2 - (d : ℝ)) := by
            field_simp
        _ ≤ 2 * (∑' w : Site d, (1 + euclidNorm w) ^ (2 - 2 * (d : ℝ)))
            / (3 : ℝ) ^ (2 - (d : ℝ)) * (1 + euclidNorm (x - y)) ^ (2 - (d : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 hB
    nlinarith
  · have hr2 := not_lt.mp hr
    set ρ : ℝ := euclidNorm (x - y) / 2 with hρdef
    have hρ : 1 ≤ ρ := by rw [hρdef]; linarith
    have hxy : euclidNorm (x - y) = 2 * ρ := by rw [hρdef]; ring
    have hyx : 2 * ρ ≤ euclidNorm (y - x) := by rw [euclidNorm_sub_comm y x, hxy]
    have hsplit1 := Finset.sum_filter_add_sum_filter_not u (fun z => euclidNorm (z - x) < ρ)
      (fun z => (1 + euclidNorm (z - x)) ^ (1 - (d : ℝ))
        * (1 + euclidNorm (z - y)) ^ (1 - (d : ℝ)))
    have hsplit2 := Finset.sum_filter_add_sum_filter_not
      (u.filter (fun z => ¬ euclidNorm (z - x) < ρ)) (fun z => euclidNorm (z - y) < ρ)
      (fun z => (1 + euclidNorm (z - x)) ^ (1 - (d : ℝ))
        * (1 + euclidNorm (z - y)) ^ (1 - (d : ℝ)))
    have hnear1 := sum_near_le hd hρ (c := x) (e := y) hxy.ge u
    have hnear2 : ∑ z ∈ (u.filter (fun z => ¬ euclidNorm (z - x) < ρ)).filter
          (fun z => euclidNorm (z - y) < ρ),
        (1 + euclidNorm (z - x)) ^ (1 - (d : ℝ)) * (1 + euclidNorm (z - y)) ^ (1 - (d : ℝ))
        ≤ 3 * 4 ^ d * (1 + ρ) ^ (2 - (d : ℝ)) := by
      calc ∑ z ∈ (u.filter (fun z => ¬ euclidNorm (z - x) < ρ)).filter
            (fun z => euclidNorm (z - y) < ρ),
          (1 + euclidNorm (z - x)) ^ (1 - (d : ℝ)) * (1 + euclidNorm (z - y)) ^ (1 - (d : ℝ))
          ≤ ∑ z ∈ u.filter (fun z => euclidNorm (z - y) < ρ),
          (1 + euclidNorm (z - x)) ^ (1 - (d : ℝ)) * (1 + euclidNorm (z - y)) ^ (1 - (d : ℝ)) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun z _ _ => ?_
            · intro z hz
              have hz' := Finset.mem_filter.mp hz
              exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz'.1).1, hz'.2⟩
            · exact mul_nonneg (Real.rpow_nonneg (by linarith [euclidNorm_nonneg (z - x)]) _)
                (Real.rpow_nonneg (by linarith [euclidNorm_nonneg (z - y)]) _)
        _ = ∑ z ∈ u.filter (fun z => euclidNorm (z - y) < ρ),
          (1 + euclidNorm (z - y)) ^ (1 - (d : ℝ)) * (1 + euclidNorm (z - x)) ^ (1 - (d : ℝ)) :=
            Finset.sum_congr rfl fun z _ => mul_comm _ _
        _ ≤ 3 * 4 ^ d * (1 + ρ) ^ (2 - (d : ℝ)) := sum_near_le hd hρ (c := y) (e := x) hyx u
    have hfar : ∑ z ∈ (u.filter (fun z => ¬ euclidNorm (z - x) < ρ)).filter
          (fun z => ¬ euclidNorm (z - y) < ρ),
        (1 + euclidNorm (z - x)) ^ (1 - (d : ℝ)) * (1 + euclidNorm (z - y)) ^ (1 - (d : ℝ))
        ≤ (1 / 3 : ℝ) ^ (1 - (d : ℝ)) * (4 * 4 ^ d * (1 + ρ) ^ (2 - (d : ℝ))) := by
      have h := sum_far_le hd hρ hxy u
      refine le_trans (le_of_eq ?_) h
      refine Finset.sum_congr ?_ fun z _ => rfl
      ext z
      simp only [Finset.mem_filter, not_lt]
      tauto
    have hρ2 : (1 + ρ) ^ (2 - (d : ℝ)) ≤ (1 / 2 : ℝ) ^ (2 - (d : ℝ))
        * (1 + euclidNorm (x - y)) ^ (2 - (d : ℝ)) := by
      rw [← Real.mul_rpow (by norm_num) hpos.le, mul_comm]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) hq
    have hcoef : 0 ≤ 2 * (3 * 4 ^ d) + (1 / 3 : ℝ) ^ (1 - (d : ℝ)) * (4 * 4 ^ d) := by positivity
    have hmain : ∑ z ∈ u, (1 + euclidNorm (z - x)) ^ (1 - (d : ℝ))
          * (1 + euclidNorm (z - y)) ^ (1 - (d : ℝ))
        ≤ (2 * (3 * 4 ^ d) + (1 / 3 : ℝ) ^ (1 - (d : ℝ)) * (4 * 4 ^ d))
          * (1 + ρ) ^ (2 - (d : ℝ)) := by nlinarith
    have hfin := mul_le_mul_of_nonneg_left hρ2 hcoef
    nlinarith

/-- The convolution of two gradient kernels on `ℤ^d`, `d ≥ 3`, is summable and bounded by
`C_d (1 + |x - y|)^{2-d}`. -/
theorem exists_tsum_rpow_mul_rpow_le (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : Site d,
      Summable (fun z : Site d =>
        (1 + euclidNorm (z - x)) ^ (1 - (d : ℝ)) * (1 + euclidNorm (z - y)) ^ (1 - (d : ℝ))) ∧
      ∑' z : Site d, (1 + euclidNorm (z - x)) ^ (1 - (d : ℝ)) *
          (1 + euclidNorm (z - y)) ^ (1 - (d : ℝ)) ≤
        C * (1 + euclidNorm (x - y)) ^ (2 - (d : ℝ)) := by
  obtain ⟨C, hC, hbound⟩ := exists_finset_sum_le (d := d) hd
  refine ⟨C, hC, fun x y => ?_⟩
  have hnn : ∀ z : Site d, 0 ≤ (1 + euclidNorm (z - x)) ^ (1 - (d : ℝ))
      * (1 + euclidNorm (z - y)) ^ (1 - (d : ℝ)) := fun z =>
    mul_nonneg (Real.rpow_nonneg (by linarith [euclidNorm_nonneg (z - x)]) _)
      (Real.rpow_nonneg (by linarith [euclidNorm_nonneg (z - y)]) _)
  have hs := summable_of_sum_le hnn (hbound x y)
  exact ⟨hs, hs.tsum_le_of_sum_le (hbound x y)⟩

end LatticeHC
