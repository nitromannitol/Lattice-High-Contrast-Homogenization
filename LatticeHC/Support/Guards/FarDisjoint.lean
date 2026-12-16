import LatticeHC.Model.Symmetry

/-!
# Far-apart families of edges are disjoint

At a nonnegative range `r`, families of edges that are far apart (`PairwiseFar r E`) are pairwise
disjoint, and the obvious map out of their disjoint union, `⟨k, e⟩ ↦ e`, is injective.
* The `ℓ^∞` distance from a site to itself is zero.
* An edge in two distinct far-apart families would have an endpoint at distance greater than
  `r ≥ 0` from itself, which is absurd.
* A coincidence `e = f` of the images forces the two indices to agree, since the families are
  disjoint, and then the two elements of that family agree.
-/

namespace LatticeHC

open LatticeProb

variable {d : ℕ}

noncomputable section

/-- The `ℓ^∞` distance from a site to itself is zero. -/
theorem supDist_self (x : Site d) : supDist x x = 0 := by
  simp [supDist, supNorm]

/-- At a nonnegative range, distinct far-apart families of edges are disjoint. -/
theorem pairwiseFar_disjoint {n : ℕ} {r : ℝ} (hr : 0 ≤ r) {E : Fin n → Set (Edge d)}
    (h : PairwiseFar r E) {k l : Fin n} (hkl : k ≠ l) : Disjoint (E k) (E l) := by
  rw [Set.disjoint_left]
  intro e he he'
  have hlt := h k l hkl e he e he' e.src (Set.mem_insert _ _) e.src (Set.mem_insert _ _)
  rw [supDist_self] at hlt
  exact absurd hlt (not_lt.mpr hr)

/-- At a nonnegative range, the map from the disjoint union of far-apart families of edges to the
edges is injective. -/
theorem pairwiseFar_sigma_injective {n : ℕ} {r : ℝ} (hr : 0 ≤ r) {E : Fin n → Set (Edge d)}
    (h : PairwiseFar r E) :
    Function.Injective (fun p : (k : Fin n) × (E k) => (p.2 : Edge d)) := by
  rintro ⟨k, e, he⟩ ⟨l, f, hf⟩ hef
  have hef' : e = f := hef
  subst hef'
  by_cases hkl : k = l
  · subst hkl
    rfl
  · exact absurd hf (Set.disjoint_left.mp (pairwiseFar_disjoint hr h hkl) he)

end

end LatticeHC
