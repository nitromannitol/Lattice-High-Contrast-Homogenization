import LatticeHC.Support.TwoScale.HomogenizedData
import LatticeHC.Support.TwoScale.DirichletInverseBounds

/-!
# The homogenized discrete solution from the bounds on the Dirichlet inverse

`exists_homogenized_discrete_bounds` with the interior Schauder hypothesis replaced by the two
bounds on the Dirichlet inverse that it is used for.
-/

open LatticeProb MeasureTheory

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- `exists_homogenized_discrete_bounds` with the Schauder hypothesis replaced by the two bounds it
is used for: the bounds `DirichletInverseBounds d` on the Dirichlet inverse. -/
theorem exists_homogenized_discrete_bounds_of (hd : 3 ≤ d)
    (hB : DirichletInverseBounds d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (D : ℝ), 0 < D → ∀ f : Euc d → ℝ, Sobolev.IsTestFn (unitCube d) f →
      ∀ (L : ℕ), 1 ≤ L → ∀ ū : Site d → ℝ, (∀ x, x ∉ openBox d L → ū x = 0) →
      (∀ x ∈ openBox d L, (L : ℝ) ^ 2 * D * ∑ i, (2 * ū x - ū (x + unit i) - ū (x - unit i)) =
        f ((L : ℝ)⁻¹ • toEuc x)) →
      (∀ x ∈ latticeCube (0 : Site d) L,
        |ū x - dirichletInverse D f ((L : ℝ)⁻¹ • toEuc x)| ≤ C * c3Norm f / (D * (L : ℝ) ^ 2)) ∧
      (∀ x, |ū x| ≤ C * c3Norm f / D) ∧
      (∀ e ∈ edgesOf (0 : Site d) L, |ū e.tgt - ū e.src| ≤ C * c3Norm f / D / L) ∧
      (∀ (x : Site d) (i j : Fin d), x ∈ latticeCube (0 : Site d) L →
        x + unit i ∈ latticeCube (0 : Site d) L → x + unit j ∈ latticeCube (0 : Site d) L →
        x + unit i + unit j ∈ latticeCube (0 : Site d) L →
        |ū (x + unit i + unit j) - ū (x + unit i) - ū (x + unit j) + ū x| ≤
          C * c3Norm f / D / (L : ℝ) ^ 2) ∧
      |((L : ℝ) ^ d)⁻¹ * ∑ x ∈ openBox d L, f ((L : ℝ)⁻¹ • toEuc x) * ū x - dirichletForm D f| ≤
        C * c3Norm f ^ 2 / (D * L) := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨C₂, hC₂, h2⟩ := hB.1
  obtain ⟨C₄, hC₄, h4⟩ := hB.2
  refine ⟨C₂ + 3 * d * C₂ + d * C₄, by positivity, ?_⟩
  intro D hD f hf L hL ū hū0 hū
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hLL : (L : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith
  have hc : 0 ≤ c3Norm f := (abs_nonneg _).trans (abs_le_c3Norm hf 0)
  obtain ⟨hsmooth, hΔ, hu0, hform⟩ := dirichletInverse_spec hd1 D hD f hf
  set u := dirichletInverse D f with hu
  set c := c3Norm f with hcdef
  set t := c / D with ht
  have ht0 : 0 ≤ t := div_nonneg hc hD.le
  have e1 : ∀ a : ℝ, a * c / D = a * t := fun a => by rw [ht, mul_div_assoc]
  have hbd : ∀ x ∈ vertexBoundary (0 : Site d) L, ū x = 0 := fun x hx => hū0 x fun h =>
    ((mem_openBox_iff_mem_latticeCube_not_mem_vertexBoundary L x).1 h).2 hx
  have hint : ∀ x ∈ latticeCube (0 : Site d) L, x ∉ vertexBoundary 0 L →
      (L : ℝ) ^ 2 * D * ∑ i, (2 * ū x - ū (x + unit i) - ū (x - unit i)) =
        f ((L : ℝ)⁻¹ • toEuc x) := fun x hx hxb =>
    hū x ((mem_openBox_iff_mem_latticeCube_not_mem_vertexBoundary L x).2 ⟨hx, hxb⟩)
  have key := abs_discrete_sub_continuum_le hd1 L hL D hD f u (hsmooth 4) (C₄ * c / D)
    (fun y i => h4 D hD f hf y i) hΔ hu0 ū hbd hint
  have hX : 0 ≤ d * C₄ * t / 96 := by positivity
  have hε : (d : ℝ) * (C₄ * c / D) / (96 * (L : ℝ) ^ 2) = (d * C₄ * t / 96) / (L : ℝ) ^ 2 := by
    rw [e1]
    field_simp
  rw [hε] at key
  set X := (d : ℝ) * C₄ * t / 96 with hXdef
  have hXL : X / (L : ℝ) ^ 2 ≤ X / L := by gcongr
  have p1 : 0 ≤ C₂ * t := by positivity
  have p2 : 0 ≤ (d : ℝ) * C₂ * t := by positivity
  have p3 : 0 ≤ (d : ℝ) * C₄ * t := by positivity
  have hb := discrete_solution_bounds L u (hsmooth 2) (C₂ * c / D) (X / (L : ℝ) ^ 2)
    (fun z => (h2 D hD f hf z).1) (fun z => (h2 D hD f hf z).2.1)
    (fun z => (h2 D hD f hf z).2.2) ū key
  have e2 : ∀ a : ℝ, a * c / (D * (L : ℝ) ^ 2) = a * t / (L : ℝ) ^ 2 := fun a => by
    rw [ht]
    field_simp
  have e3 : ∀ a : ℝ, a * c / D / L = a * t / L := fun a => by rw [e1]
  have e4 : ∀ a : ℝ, a * c / D / (L : ℝ) ^ 2 = a * t / (L : ℝ) ^ 2 := fun a => by rw [e1]
  have hXd : X / L ≤ X := div_le_self hX hL1
  have hmemBox : ∀ x ∈ openBox d L, x ∈ latticeCube (0 : Site d) L := fun x hx =>
    ((mem_openBox_iff_mem_latticeCube_not_mem_vertexBoundary L x).1 hx).1
  refine ⟨fun x hx => ?_, fun x => ?_, ?_, ?_, ?_⟩
  · refine (key x hx).trans ?_
    rw [e2]
    gcongr
    linarith [hXdef]
  · by_cases hx : x ∈ latticeCube (0 : Site d) L
    · refine (hb.1 x hx).trans ?_
      rw [e1, e1]
      linarith [hXL, hXd, hXdef]
    · rw [hū0 x fun h => hx (hmemBox x h), abs_zero]
      positivity
  · rintro ⟨x, j⟩ he
    simp only [edgesOf, Finset.mem_filter, Edge.tgt, Finset.mem_product, Finset.mem_univ,
      and_true] at he
    refine (hb.2.1 x j he.1 he.2).trans ?_
    rw [e3, e3]
    calc C₂ * t / L + 2 * (X / (L : ℝ) ^ 2) ≤ C₂ * t / L + 2 * (X / L) := by linarith [hXL]
      _ = (C₂ * t + 2 * X) / L := by ring
      _ ≤ (C₂ + 3 * d * C₂ + d * C₄) * t / L := by
        gcongr
        linarith [hXdef]
  · intro x i j hx hxi hxj hxij
    refine (hb.2.2 x i j hx hxi hxj hxij).trans ?_
    rw [e4, e4]
    calc C₂ * t / (L : ℝ) ^ 2 + 4 * (X / (L : ℝ) ^ 2) = (C₂ * t + 4 * X) / (L : ℝ) ^ 2 := by ring
      _ ≤ (C₂ + 3 * d * C₂ + d * C₄) * t / (L : ℝ) ^ 2 := by
        gcongr
        linarith [hXdef]
  · rw [hform]
    have hA := abs_riemann_sum_mul_sub_integral_le hd1 L hL hf (hsmooth 1) (M := C₂ * c / D)
      (fun z => (h2 D hD f hf z).1) (fun z => (h2 D hD f hf z).2.1)
    have hB := abs_weighted_sum_sub_le L hL hf ū (u := u) (ε := X / (L : ℝ) ^ 2) (by positivity)
      (fun x hx => key x (hmemBox x hx))
    refine (abs_sub_le _ (((L : ℝ) ^ d)⁻¹ * ∑ x ∈ openBox d L,
      f ((L : ℝ)⁻¹ • toEuc x) * u ((L : ℝ)⁻¹ • toEuc x)) _).trans ?_
    refine (add_le_add hB hA).trans ?_
    have e5 : (C₂ + 3 * d * C₂ + d * C₄) * c ^ 2 / (D * L) =
        (C₂ + 3 * d * C₂ + d * C₄) * c * t / L := by
      rw [ht]
      field_simp
    have e6 : 3 * (d : ℝ) * c * (C₂ * c / D) / L = 3 * d * C₂ * c * t / L := by
      rw [ht]
      field_simp
    have h7 : c * (X / (L : ℝ) ^ 2) ≤ c * X / L := by
      calc c * (X / (L : ℝ) ^ 2) ≤ c * (X / L) := mul_le_mul_of_nonneg_left hXL hc
        _ = c * X / L := by ring
    rw [e5, e6]
    calc c * (X / (L : ℝ) ^ 2) + 3 * d * C₂ * c * t / L
        ≤ c * X / L + 3 * d * C₂ * c * t / L := by linarith [h7]
      _ = (c * X + 3 * d * C₂ * c * t) / L := by ring
      _ ≤ (C₂ + 3 * d * C₂ + d * C₄) * c * t / L := by
        gcongr
        rw [hXdef]
        nlinarith [mul_nonneg p1 hc, mul_nonneg p2 hc, mul_nonneg p3 hc]

end LatticeHC

end
