import LatticeHC.Support.WeakNorm.OscConst
import LatticeHC.Support.WeakNorm.TriadicRegroup

/-!
# Nesting of block averages

Averaging over the subcubes of scale `k` of
a triadic cube the scale-`j` block mean squares inside each (`j ≤ k`) gives the scale-`j` block mean
square of the whole cube, and the face-weighted average of the cube is the average of those of its
subcubes; both by the regrouping `(y, y') ↦ 3^{k−j} y + y'` of the triadic indices.
-/

open LatticeProb

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- **Regrouping the children by their ancestors at any coarser scale.** For `j ≤ k ≤ n`, a sum
over the children at scale `j` of `Z + {0, …, 3^n}^d` is the sum over the children at scale `k`
of the sum over their children at scale `j`: the index `y ∈ {0, …, 3^{n−j} − 1}^d` is
`3^{k−j} y' + y''` with `y' ∈ {0, …, 3^{n−k} − 1}^d` and `y'' ∈ {0, …, 3^{k−j} − 1}^d`. -/
theorem sum_triadicIndex_regroup_of_le {β : Type*} [AddCommMonoid β] (Z : Site d) {n k j : ℕ}
    (hjk : j ≤ k) (hkn : k ≤ n) (f : Site d → β) :
    ∑ y ∈ triadicIndex d (n - j), f (triadicCorner Z j y) =
      ∑ y ∈ triadicIndex d (n - k), ∑ y' ∈ triadicIndex d (k - j),
        f (triadicCorner (triadicCorner Z k y) j y') := by
  have hn : n - j = (n - k) + (k - j) := by omega
  have hm : 0 < 3 ^ (k - j) := by positivity
  rw [← Finset.sum_product' (f := fun y y' =>
    f (triadicCorner (triadicCorner Z k y) j y'))]
  refine Finset.sum_nbij' (fun y => ((fun i => y i / 3 ^ (k - j)), (fun i => y i % 3 ^ (k - j))))
    (fun p => fun i => 3 ^ (k - j) * p.1 i + p.2 i) ?_ ?_ ?_ ?_ ?_
  · intro y hy
    rw [mem_triadicIndex] at hy
    rw [Finset.mem_product, mem_triadicIndex, mem_triadicIndex]
    refine ⟨fun i => ?_, fun i => Nat.mod_lt _ hm⟩
    have := hy i
    rw [hn, pow_add, mul_comm] at this
    exact Nat.div_lt_of_lt_mul this
  · rintro ⟨y, y'⟩ hp
    rw [Finset.mem_product, mem_triadicIndex, mem_triadicIndex] at hp
    rw [mem_triadicIndex, hn]
    intro i
    have h1 : y i < 3 ^ (n - k) := hp.1 i
    have h2 : y' i < 3 ^ (k - j) := hp.2 i
    simp only
    rw [pow_add, mul_comm (3 ^ (n - k))]
    calc 3 ^ (k - j) * y i + y' i < 3 ^ (k - j) * y i + 3 ^ (k - j) := by omega
      _ = 3 ^ (k - j) * (y i + 1) := by ring
      _ ≤ 3 ^ (k - j) * 3 ^ (n - k) := Nat.mul_le_mul_left _ h1
  · intro y _
    funext i
    simp only
    exact Nat.div_add_mod (y i) _
  · rintro ⟨y, y'⟩ hp
    rw [Finset.mem_product, mem_triadicIndex, mem_triadicIndex] at hp
    refine Prod.ext ?_ ?_
    · funext i
      have h2 : y' i < 3 ^ (k - j) := hp.2 i
      show (3 ^ (k - j) * y i + y' i) / 3 ^ (k - j) = y i
      rw [Nat.mul_add_div hm, Nat.div_eq_of_lt h2, add_zero]
    · funext i
      have h2 : y' i < 3 ^ (k - j) := hp.2 i
      show (3 ^ (k - j) * y i + y' i) % 3 ^ (k - j) = y' i
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h2]
  · intro y _
    congr 1
    funext i
    simp only [triadicCorner, Pi.add_apply]
    have h := Nat.div_add_mod (y i) (3 ^ (k - j))
    have hk : 3 ^ k = 3 ^ (k - j) * 3 ^ j := by rw [← pow_add]; congr 1; omega
    rw [hk]
    generalize y i / 3 ^ (k - j) = a at h ⊢
    generalize y i % 3 ^ (k - j) = b at h ⊢
    rw [← h]
    push_cast
    ring

/-- The number of subcubes multiplies along a chain of scales: the index set `{0, …, 3^{a+b} − 1}^d`
has `|{0, …, 3^a − 1}^d| · |{0, …, 3^b − 1}^d|` elements. -/
theorem card_triadicIndex_add (a b : ℕ) :
    (triadicIndex d (a + b)).card = (triadicIndex d a).card * (triadicIndex d b).card := by
  rw [card_triadicIndex_eq_pow, card_triadicIndex_eq_pow, card_triadicIndex_eq_pow, pow_add,
    mul_pow]

/-- The index set `{0, …, 3^0 − 1}^d` is the singleton `{0}`. -/
theorem triadicIndex_zero : triadicIndex d 0 = {0} := by
  ext y
  rw [mem_triadicIndex, Finset.mem_singleton]
  constructor
  · intro h
    funext i
    have := h i
    simpa using this
  · rintro rfl i
    simp

/-- **Face-weighted averages nest, in terms of the number of levels `t = n − k`**: the average over
the `3^{dt}` subcubes of side `3^k` of `Z + {0, …, 3^{k+t}}^d` of their face-weighted averages is
the face-weighted average of the whole cube. -/
theorem avg_cubeAvg_triadicCorner_add (k t : ℕ) (f : Edge d → ℝ) :
    ∀ Z : Site d, ((triadicIndex d t).card : ℝ)⁻¹ * ∑ y ∈ triadicIndex d t,
        cubeAvg (triadicCorner Z k y) (3 ^ k) f = cubeAvg Z (3 ^ (k + t)) f := by
  induction t with
  | zero =>
    intro Z
    have h0 : triadicCorner Z k 0 = Z := by
      funext i
      simp [triadicCorner]
    simp [triadicIndex_zero, h0]
  | succ t ih =>
    intro Z
    have hcard : ((triadicIndex d (t + 1)).card : ℝ) =
        ((triadicIndex d t).card : ℝ) * ((triadicIndex d 1).card : ℝ) := by
      rw [card_triadicIndex_add, Nat.cast_mul]
    have hreg := sum_triadicIndex_regroup_of_le Z (n := k + (t + 1)) (k := k + t) (j := k)
      (by omega) (by omega) (fun x => cubeAvg x (3 ^ k) f)
    rw [show k + (t + 1) - k = t + 1 by omega, show k + (t + 1) - (k + t) = 1 by omega,
      show k + t - k = t by omega] at hreg
    rw [hreg, hcard, show k + (t + 1) = (k + t) + 1 by omega,
      cubeAvg_eq_avg_triadicCorner_children Z (k + t) f]
    have hchild : ∀ y' ∈ triadicIndex d 1, cubeAvg (triadicCorner Z (k + t) y') (3 ^ (k + t)) f =
        ((triadicIndex d t).card : ℝ)⁻¹ * ∑ y ∈ triadicIndex d t,
          cubeAvg (triadicCorner (triadicCorner Z (k + t) y') k y) (3 ^ k) f :=
      fun y' _ => (ih (triadicCorner Z (k + t) y')).symm
    rw [Finset.sum_congr rfl hchild, ← Finset.mul_sum]
    ring

/-- **Block averages nest**: averaging over
the subcubes `Q` of scale `k` of `Z + {0, …, 3^n}^d` the mean square of the block means of `G` at
scale `j ≤ k` inside `Q` gives the mean square at scale `j` in the whole cube. -/
theorem avg_blockSq_triadicCorner_eq (Z : Site d) {n k j : ℕ} (hjk : j ≤ k) (hkn : k ≤ n)
    (G : Edge d → ℝ) :
    ((triadicIndex d (n - k)).card : ℝ)⁻¹ * ∑ y ∈ triadicIndex d (n - k),
        blockSq (triadicCorner Z k y) k j G = blockSq Z n j G := by
  have hn : n - j = (n - k) + (k - j) := by omega
  have hcard : ((triadicIndex d (n - j)).card : ℝ) =
      ((triadicIndex d (n - k)).card : ℝ) * ((triadicIndex d (k - j)).card : ℝ) := by
    rw [hn, card_triadicIndex_add, Nat.cast_mul]
  have hreg := sum_triadicIndex_regroup_of_le Z hjk hkn
    (fun x => blockMean x (3 ^ j) G ⬝ᵥ blockMean x (3 ^ j) G)
  simp only [blockSq, blockPair]
  rw [hreg, hcard, ← Finset.mul_sum]
  ring

/-- The face-weighted average over a cube is the average of the face-weighted averages over its
subcubes of scale `k`. -/
theorem avg_cubeAvg_triadicCorner_eq (Z : Site d) {n k : ℕ} (hkn : k ≤ n) (f : Edge d → ℝ) :
    ((triadicIndex d (n - k)).card : ℝ)⁻¹ * ∑ y ∈ triadicIndex d (n - k),
        cubeAvg (triadicCorner Z k y) (3 ^ k) f = cubeAvg Z (3 ^ n) f := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hkn
  rw [Nat.add_sub_cancel_left]
  exact avg_cubeAvg_triadicCorner_add k t f Z

end LatticeHC

end
