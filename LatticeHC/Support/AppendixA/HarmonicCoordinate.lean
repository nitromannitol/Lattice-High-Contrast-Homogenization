import LatticeHC.Support.AppendixA.CoarseDefs
import LatticeHC.Support.Lattice.Membership

/-!
# The harmonic coordinate

A stationary field with zero curl and zero divergence for the conductances is the gradient of an
`L_c`-harmonic function on the lattice, the line sum along coordinate paths (`l:diffusivity`).
-/

universe u

open MeasureTheory ProbabilityTheory Filter Topology LatticeProb Matrix
open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- The oriented sum of `f` over `[0, n)`, negated over `[n, 0)` when `n < 0`. -/
private def lineSum (f : ℤ → ℝ) (n : ℤ) : ℝ :=
  (∑ k ∈ Finset.range n.toNat, f k) - ∑ k ∈ Finset.range (-n).toNat, f (-(k : ℤ) - 1)

/-- The oriented sum up to `0` is empty. -/
private lemma lineSum_zero (f : ℤ → ℝ) : lineSum f 0 = 0 := by simp [lineSum]

/-- The oriented sum up to `n + 1` adds the term `f n` to the oriented sum up to `n`. -/
private lemma lineSum_succ (f : ℤ → ℝ) (n : ℤ) : lineSum f (n + 1) = lineSum f n + f n := by
  rcases le_or_gt 0 n with hn | hn
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    have h1 : ((m : ℤ) + 1).toNat = m + 1 := by omega
    have h2 : (-((m : ℤ) + 1)).toNat = 0 := by omega
    have h3 : (-(m : ℤ)).toNat = 0 := by omega
    simp only [lineSum, h1, h2, h3, Int.toNat_natCast, Finset.sum_range_succ]
    simp
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -((m : ℤ) + 1) := ⟨(-n - 1).toNat, by omega⟩
    have h1 : (-((m : ℤ) + 1) + 1).toNat = 0 := by omega
    have h2 : (-(-((m : ℤ) + 1) + 1)).toNat = m := by omega
    have h3 : (-((m : ℤ) + 1)).toNat = 0 := by omega
    have h4 : (-(-((m : ℤ) + 1))).toNat = m + 1 := by omega
    simp only [lineSum, h1, h2, h3, h4, Finset.sum_range_succ]
    simp
    ring_nf

/-- The oriented sum of a telescoping difference. -/
private lemma lineSum_telescope (h : ℤ → ℝ) (m : ℤ) :
    lineSum (fun n => h (n + 1) - h n) m = h m - h 0 := by
  induction m using Int.induction_on with
  | zero => simp [lineSum_zero]
  | succ i ih => rw [lineSum_succ, ih]; ring
  | pred i ih =>
    have h1 := lineSum_succ (fun n => h (n + 1) - h n) (-(i : ℤ) - 1)
    have h2 : (-(i : ℤ) - 1 + 1) = -(i : ℤ) := by ring
    beta_reduce at h1
    rw [h2] at h1
    linarith

/-- The oriented sum is additive in the integrand. -/
private lemma lineSum_sub (f f' : ℤ → ℝ) (n : ℤ) :
    lineSum (fun k => f' k - f k) n = lineSum f' n - lineSum f n := by
  simp only [lineSum, Finset.sum_sub_distrib]
  ring

/-- The unit vector `unit j` has coordinate `0` at every `k ≠ j`. -/
private lemma unit_apply_of_ne {j k : Fin d} (h : k ≠ j) : (unit j : Site d) k = 0 := by
  simp [unit, h]

/-- The unit vector `unit j` has coordinate `1` at `j`. -/
private lemma unit_apply_self (j : Fin d) : (unit j : Site d) j = 1 := by
  simp [unit]

/-- The site agreeing with `x` in the coordinates `k < m` and vanishing elsewhere. -/
private def truncSite (m : ℕ) (x : Site d) : Site d := fun k => if (k : ℕ) < m then x k else 0

/-- One more unit step in a coordinate that is not truncated away changes nothing. -/
private lemma truncSite_add_unit_of_le {i j : Fin d} (hij : (i : ℕ) ≤ (j : ℕ)) (x : Site d) :
    truncSite (i : ℕ) (x + unit j) = truncSite (i : ℕ) x := by
  funext k
  by_cases hk : (k : ℕ) < (i : ℕ)
  · have hkj : k ≠ j := fun h => by subst h; omega
    simp [truncSite, hk, unit_apply_of_ne hkj]
  · simp [truncSite, hk]

/-- A unit step in a coordinate below `i` commutes with the truncation at `i`. -/
private lemma truncSite_add_unit_of_lt {i j : Fin d} (hij : (j : ℕ) < (i : ℕ)) (x : Site d) :
    truncSite (i : ℕ) (x + unit j) = truncSite (i : ℕ) x + unit j := by
  funext k
  by_cases hk : (k : ℕ) < (i : ℕ)
  · simp [truncSite, hk]
  · have hkj : k ≠ j := fun h => by subst h; omega
    simp [truncSite, hk, unit_apply_of_ne hkj]

/-- Replacing the coordinate `i` commutes with adding a unit vector in another direction. -/
private lemma update_add_unit_of_ne {i j : Fin d} (hij : i ≠ j) (y : Site d) (n : ℤ) :
    Function.update (y + unit j) i n = Function.update y i n + unit j := by
  funext k
  by_cases hk : k = i
  · subst hk
    simp [unit_apply_of_ne hij]
  · simp [Function.update_of_ne hk]

/-- Filling in the coordinate `i` of the truncation at `i` gives the truncation at `i + 1`. -/
private lemma update_truncSite_self (x : Site d) (i : Fin d) :
    Function.update (truncSite (i : ℕ) x) i (x i) = truncSite ((i : ℕ) + 1) x := by
  funext k
  by_cases hk : k = i
  · subst hk
    simp [truncSite]
  · have hne : (k : ℕ) ≠ (i : ℕ) := fun h => hk (Fin.ext h)
    have : (k : ℕ) < (i : ℕ) + 1 ↔ (k : ℕ) < (i : ℕ) := by omega
    simp [Function.update_of_ne hk, truncSite, this]

/-- The truncation at `i` has vanishing coordinate `i`. -/
private lemma update_truncSite_zero (x : Site d) (i : Fin d) :
    Function.update (truncSite (i : ℕ) x) i 0 = truncSite (i : ℕ) x := by
  funext k
  by_cases hk : k = i
  · subst hk
    simp [truncSite]
  · simp [Function.update_of_ne hk]

/-- The contribution of the coordinate `i` to the path sum of `g` from `0` to `x`, which moves
through the sites `truncSite i x`, then changes the `i`-th coordinate from `0` to `x i`. -/
private def lineTerm (g : Site d → Fin d → ℝ) (x : Site d) (i : Fin d) : ℝ :=
  lineSum (fun n => g (Function.update (truncSite (i : ℕ) x) i n) i) (x i)

/-- The potential of `g`: the sum of `g` along the coordinate path from `0` to `x`. -/
private def pathPotential (g : Site d → Fin d → ℝ) (x : Site d) : ℝ := ∑ i, lineTerm g x i

/-- A unit step in direction `j` changes the contribution of the coordinate `i` by a difference
of values of `g` along the truncated path. -/
private lemma lineTerm_add_unit (g : Site d → Fin d → ℝ)
    (hg : ∀ (x : Site d) (i j : Fin d), g (x + unit i) j - g x j = g (x + unit j) i - g x i)
    (x : Site d) (j i : Fin d) :
    lineTerm g (x + unit j) i - lineTerm g x i =
      (if (j : ℕ) < (i : ℕ) + 1 then g (truncSite ((i : ℕ) + 1) x) j else 0) -
        (if (j : ℕ) < (i : ℕ) then g (truncSite (i : ℕ) x) j else 0) := by
  rcases lt_trichotomy (i : ℕ) (j : ℕ) with hij | hij | hij
  · have hne : i ≠ j := fun h => by subst h; omega
    have h2 : (x + unit j) i = x i := by simp [unit_apply_of_ne hne]
    have h3 : ¬ ((j : ℕ) < (i : ℕ) + 1) := by omega
    have h4 : ¬ ((j : ℕ) < (i : ℕ)) := by omega
    unfold lineTerm
    rw [truncSite_add_unit_of_le hij.le, h2]
    simp [h3, h4]
  · have hi : i = j := Fin.ext hij
    subst hi
    have h2 : (x + unit i) i = x i + 1 := by simp [unit_apply_self]
    unfold lineTerm
    rw [truncSite_add_unit_of_le le_rfl, h2, lineSum_succ, add_sub_cancel_left]
    simp [update_truncSite_self]
  · have hne : i ≠ j := fun h => by subst h; omega
    have h2 : (x + unit j) i = x i := by simp [unit_apply_of_ne hne]
    have h3 : (j : ℕ) < (i : ℕ) + 1 := by omega
    unfold lineTerm
    rw [truncSite_add_unit_of_lt hij, h2]
    simp only [update_add_unit_of_ne hne]
    rw [← lineSum_sub]
    have hfun : (fun n => g (Function.update (truncSite (i : ℕ) x) i n + unit j) i -
        g (Function.update (truncSite (i : ℕ) x) i n) i) =
        fun n => g (Function.update (truncSite (i : ℕ) x) i (n + 1)) j -
          g (Function.update (truncSite (i : ℕ) x) i n) j := by
      funext n
      rw [hg, update_add_unit]
    rw [hfun, lineSum_telescope (fun n => g (Function.update (truncSite (i : ℕ) x) i n) j),
      update_truncSite_self, update_truncSite_zero]
    simp [h3, hij]

/-- A field `g` with zero discrete curl is the gradient of its path potential. -/
private lemma pathPotential_add_unit_sub (g : Site d → Fin d → ℝ)
    (hg : ∀ (x : Site d) (i j : Fin d), g (x + unit i) j - g x j = g (x + unit j) i - g x i)
    (x : Site d) (j : Fin d) : pathPotential g (x + unit j) - pathPotential g x = g x j := by
  set H : ℕ → ℝ := fun m => if (j : ℕ) < m then g (truncSite m x) j else 0 with hH
  unfold pathPotential
  rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl (fun i _ => lineTerm_add_unit g hg x j i)]
  have h : ∑ i : Fin d, ((if (j : ℕ) < (i : ℕ) + 1 then g (truncSite ((i : ℕ) + 1) x) j else 0) -
      (if (j : ℕ) < (i : ℕ) then g (truncSite (i : ℕ) x) j else 0)) = H d - H 0 :=
    (Fin.sum_univ_eq_sum_range (fun i : ℕ => H (i + 1) - H i) d).trans
      (Finset.sum_range_sub H d)
  have hd : truncSite d x = x := by
    funext k
    simp [truncSite]
  rw [h]
  simp [hH, hd, j.is_lt]

/-- The path potential at a fixed site is a finite sum of coordinates of `g`, hence measurable
when the coordinates of `g` are. -/
private lemma measurable_pathPotential {Ω : Type*} [MeasurableSpace Ω]
    (G : Ω → Site d → Fin d → ℝ) (hG : ∀ y j, Measurable fun ω => G ω y j) (x : Site d) :
    Measurable fun ω => pathPotential (G ω) x := by
  unfold pathPotential lineTerm lineSum
  refine Finset.measurable_sum _ fun i _ => ?_
  exact (Finset.measurable_sum _ fun k _ => hG _ _).sub
    (Finset.measurable_sum _ fun k _ => hG _ _)

/-- **The harmonic coordinate** (proof of `l:diffusivity`, "summing `F_p` along lattice
paths defines the harmonic coordinate `v_p`"). A measurable stationary field `F` with zero curl is
the gradient of a potential `v` with `v(x + e_j) - v(x) = F_j(τ_x ω)`: define `v` by summing
`F(τ_y ω)` along the coordinate path `0 → x` (all identities hold almost surely for the countably
many `x`, by measure preservation), and zero curl gives path independence. A zero-divergence field
gives
`L_c v = 0` a.s. at every site: `L_c v(x) = -Σ_j (c_{x,j}F_j(τ_x ω) - c_{x-e_j,j}F_j(τ_{x-e_j}ω))`
and `c ω (x + e) = c (τ_x ω) e` (stationarity). -/
theorem harmonic_coordinate {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (τ : LatticeAction d μ) {c : Ω → Edge d → ℝ}
     (hst : IsStationary τ c) {F : Ω → Fin d → ℝ}
    (hFm : ∀ j, Measurable fun ω => F ω j)
    (hcurl : ∀ i j : Fin d, ∀ᵐ ω ∂μ,
      F (τ.act (unit i) ω) j - F ω j = F (τ.act (unit j) ω) i - F ω i)
    (hdiv : ∀ᵐ ω ∂μ,
      ∑ j, (c ω (0, j) * F ω j - c ω (-unit j, j) * F (τ.act (-unit j) ω) j) = 0) :
    ∃ v : Ω → Site d → ℝ, (∀ x, Measurable fun ω => v ω x) ∧
      (∀ᵐ ω ∂μ, ∀ (x : Site d) (j : Fin d), v ω (x + unit j) - v ω x = F (τ.act x ω) j) ∧
      ∀ᵐ ω ∂μ, ∀ x : Site d, condLaplacian (c ω) (v ω) x = 0 := by
  have hmp : ∀ x : Site d, MeasurePreserving (τ.act x) μ μ := fun x =>
    ⟨τ.measurable_act x, τ.map_act x⟩
  have hcurl' : ∀ᵐ ω ∂μ, ∀ (x : Site d) (i j : Fin d),
      F (τ.act (x + unit i) ω) j - F (τ.act x ω) j =
        F (τ.act (x + unit j) ω) i - F (τ.act x ω) i := by
    rw [ae_all_iff]
    intro x
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    filter_upwards [(hmp x).quasiMeasurePreserving.ae (hcurl i j)] with ω hω
    rw [← τ.act_add, ← τ.act_add, add_comm (unit i) x, add_comm (unit j) x] at hω
    exact hω
  have hgrad : ∀ᵐ ω ∂μ, ∀ (x : Site d) (j : Fin d),
      pathPotential (fun y k => F (τ.act y ω) k) (x + unit j) -
        pathPotential (fun y k => F (τ.act y ω) k) x = F (τ.act x ω) j := by
    filter_upwards [hcurl'] with ω hω x j
    exact pathPotential_add_unit_sub _ (fun y i k => hω y i k) x j
  refine ⟨fun ω => pathPotential (fun y k => F (τ.act y ω) k), fun x => ?_, hgrad, ?_⟩
  · exact measurable_pathPotential (fun ω y k => F (τ.act y ω) k)
      (fun y k => (hFm k).comp (τ.measurable_act y)) x
  · rw [ae_all_iff]
    intro x
    have hd := (hmp x).quasiMeasurePreserving.ae hdiv
    have h0 : ∀ᵐ ω ∂μ, ∀ j : Fin d, c ω (x + (0 : Site d), j) = c (τ.act x ω) (0, j) := by
      rw [ae_all_iff]
      intro j
      exact hst x (0, j)
    have h1 : ∀ᵐ ω ∂μ, ∀ j : Fin d,
        c ω (x + -unit j, j) = c (τ.act x ω) (-unit j, j) := by
      rw [ae_all_iff]
      intro j
      exact hst x (-unit j, j)
    filter_upwards [hgrad, hd, h0, h1] with ω hg hd0 h0 h1
    have key : condLaplacian (c ω) (pathPotential (fun y k => F (τ.act y ω) k)) x =
        -(∑ j, (c (τ.act x ω) (0, j) * F (τ.act x ω) j -
          c (τ.act x ω) (-unit j, j) * F (τ.act (-unit j) (τ.act x ω)) j)) := by
      unfold condLaplacian
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have e1 := hg x j
      have e2 : pathPotential (fun y k => F (τ.act y ω) k) x -
          pathPotential (fun y k => F (τ.act y ω) k) (x - unit j) =
          F (τ.act (-unit j) (τ.act x ω)) j := by
        have := hg (x - unit j) j
        rw [sub_add_cancel] at this
        rw [this, ← τ.act_add, add_comm, sub_eq_add_neg]
      have e3 : c ω (x, j) = c (τ.act x ω) (0, j) := by simpa using h0 j
      have e4 : c ω (x - unit j, j) = c (τ.act x ω) (-unit j, j) := by
        simpa [sub_eq_add_neg] using h1 j
      rw [e3, e4, e2]
      have e5 : pathPotential (fun y k => F (τ.act y ω) k) x -
          pathPotential (fun y k => F (τ.act y ω) k) (x + unit j) = -F (τ.act x ω) j := by
        linarith
      rw [e5]
      ring
    rw [key, hd0, neg_zero]

end LatticeHC

end
