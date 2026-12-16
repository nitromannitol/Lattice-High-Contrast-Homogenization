import LatticeHC.Support.AppendixA.CoarseDefs

/-!
# Measurability of the coarse-grained matrices of a fixed cube

The entries of `A_□` and `B_□` of a fixed cube, as functions of the conductances on its edges, are
measurable (countable infima and suprema of continuous energies; Appendix A, `e:energy`, `e:AB`).
For positive conductances `p ⬝ᵥ A_□ p` is the infimum of the energy over the countably many
admissible functions with rational values, because the energy is continuous in the values and
bounded below by zero; symmetrically `q ⬝ᵥ B_□ q` is a countable supremum, and the entries follow
by polarization. The congruence, density and polarization lemmas of this argument are public.
-/

universe u

open MeasureTheory ProbabilityTheory Filter Topology LatticeProb Matrix
open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- The conductance field on all edges obtained from values `ξ` on the edges of `□`, extended by
`1` off `□`. -/
private def edgeExtension (z : Site d) (L : ℕ) (ξ : edgesOf z L → ℝ) : Edge d → ℝ :=
  fun e => if he : e ∈ edgesOf z L then ξ ⟨e, he⟩ else 1

open Classical in
/-- Extend a value function on the lattice cube `z + {0,…,L}^d` to the whole lattice, forcing the
vertex boundary to the affine function `affine p` and all values outside the cube to zero. -/
private def cubeExtendAt (z : Site d) (L : ℕ) (p : Fin d → ℝ)
    (v : ↥(latticeCube z L) → ℝ) : Site d → ℝ :=
  fun x => if hx : x ∈ latticeCube z L then
    if x ∈ vertexBoundary z L then affine p x else v ⟨x, hx⟩
  else 0

open Classical in
/-- Extend a value function on the lattice cube `z + {0,…,L}^d` to the whole lattice, with all
values outside the cube zero. -/
private def cubeValuesAt (z : Site d) (L : ℕ) (v : ↥(latticeCube z L) → ℝ) : Site d → ℝ :=
  fun x => if hx : x ∈ latticeCube z L then v ⟨x, hx⟩ else 0

/-- The value of `cubeExtendAt z L p v` at a site is continuous in `v`. -/
private lemma continuous_cubeExtendAt_apply (z : Site d) (L : ℕ) (p : Fin d → ℝ) (x : Site d) :
    Continuous fun v : ↥(latticeCube z L) → ℝ => cubeExtendAt z L p v x := by
  unfold cubeExtendAt
  split_ifs with hx hb
  · exact continuous_const
  · exact continuous_apply (⟨x, hx⟩ : ↥(latticeCube z L))
  · exact continuous_const

/-- The value of `cubeValuesAt z L v` at a site is continuous in `v`. -/
private lemma continuous_cubeValuesAt_apply (z : Site d) (L : ℕ) (x : Site d) :
    Continuous fun v : ↥(latticeCube z L) → ℝ => cubeValuesAt z L v x := by
  unfold cubeValuesAt
  split_ifs with hx
  · exact continuous_apply (⟨x, hx⟩ : ↥(latticeCube z L))
  · exact continuous_const

/-- The Dirichlet energy of `cubeExtendAt z L p v` is continuous in `v`. -/
private lemma continuous_cubeEnergy_cubeExtendAt (c : Edge d → ℝ) (z : Site d) (L : ℕ)
    (p : Fin d → ℝ) :
    Continuous fun v : ↥(latticeCube z L) → ℝ => cubeEnergy c z L (cubeExtendAt z L p v) := by
  unfold cubeEnergy
  apply Continuous.mul continuous_const
  apply continuous_finsetSum
  intro e he
  exact Continuous.mul (continuous_const.mul continuous_const)
    (((continuous_cubeExtendAt_apply z L p e.tgt).sub
      (continuous_cubeExtendAt_apply z L p e.src)).pow 2)

/-- The Dirichlet energy of `cubeValuesAt z L v` is continuous in `v`. -/
private lemma continuous_cubeEnergy_cubeValuesAt (c : Edge d → ℝ) (z : Site d) (L : ℕ) :
    Continuous fun v : ↥(latticeCube z L) → ℝ => cubeEnergy c z L (cubeValuesAt z L v) := by
  unfold cubeEnergy
  apply Continuous.mul continuous_const
  apply continuous_finsetSum
  intro e he
  exact Continuous.mul (continuous_const.mul continuous_const)
    (((continuous_cubeValuesAt_apply z L e.tgt).sub
      (continuous_cubeValuesAt_apply z L e.src)).pow 2)

/-- Each component of the mean gradient of `cubeValuesAt z L v` is continuous in `v`. -/
private lemma continuous_cubeMeanGrad_cubeValuesAt (z : Site d) (L : ℕ) (j : Fin d) :
    Continuous fun v : ↥(latticeCube z L) → ℝ => cubeMeanGrad z L (cubeValuesAt z L v) j := by
  unfold cubeMeanGrad
  apply Continuous.mul continuous_const
  apply continuous_finsetSum
  intro e he
  exact Continuous.mul continuous_const
    ((continuous_cubeValuesAt_apply z L e.tgt).sub (continuous_cubeValuesAt_apply z L e.src))

/-- The Neumann objective `2 q · 𝒢(u) - ℰ(u)` of `cubeValuesAt z L v` is continuous in `v`. -/
private lemma continuous_objective_cubeValuesAt (c : Edge d → ℝ) (z : Site d) (L : ℕ)
    (q : Fin d → ℝ) :
    Continuous fun v : ↥(latticeCube z L) → ℝ =>
      2 * (q ⬝ᵥ cubeMeanGrad z L (cubeValuesAt z L v)) - cubeEnergy c z L (cubeValuesAt z L v) := by
  apply Continuous.sub
  · apply Continuous.mul continuous_const
    unfold dotProduct
    apply continuous_finsetSum
    intro j hj
    exact Continuous.mul continuous_const (continuous_cubeMeanGrad_cubeValuesAt z L j)
  · exact continuous_cubeEnergy_cubeValuesAt c z L

/-- The mean gradient only depends on the values on the lattice cube. -/
lemma cubeMeanGrad_congr_of_agree_on_cube {z : Site d} {L : ℕ}
    {u u' : Site d → ℝ} (h : ∀ x ∈ latticeCube z L, u x = u' x) :
    cubeMeanGrad z L u = cubeMeanGrad z L u' := by
  funext j
  unfold cubeMeanGrad
  congr 1
  apply Finset.sum_congr rfl
  intro e he
  have hmem : e ∈ edgesOf z L := (Finset.mem_filter.1 he).1
  have hs : e.1 ∈ latticeCube z L := (Finset.mem_product.1 (Finset.mem_filter.1 hmem).1).1
  have ht : e.tgt ∈ latticeCube z L := (Finset.mem_filter.1 hmem).2
  rw [h e.src hs, h e.tgt ht]

/-- The Neumann objective only depends on the values on the lattice cube. -/
lemma objective_congr_of_agree_on_cube {c : Edge d → ℝ} {z : Site d} {L : ℕ}
    {q : Fin d → ℝ} {u u' : Site d → ℝ} (h : ∀ x ∈ latticeCube z L, u x = u' x) :
    2 * (q ⬝ᵥ cubeMeanGrad z L u) - cubeEnergy c z L u
      = 2 * (q ⬝ᵥ cubeMeanGrad z L u') - cubeEnergy c z L u' := by
  rw [cubeMeanGrad_congr_of_agree_on_cube h, cubeEnergy_congr h]

/-- For a continuous real function on a topological space and a dense parametrization, the infimum
over the parametrization is at most the value at any point. -/
lemma iInf_le_of_continuous {ι X : Type*} [TopologicalSpace X]
    (f : ι → X) (hf : DenseRange f) (F : X → ℝ) (hF : Continuous F)
    (hbd : BddBelow (Set.range (F ∘ f))) (x : X) : ⨅ i, F (f i) ≤ F x := by
  apply le_of_forall_pos_le_add
  intro ε hε
  have hmem : F ⁻¹' (Set.Iio (F x + ε)) ∈ nhds x := by
    apply IsOpen.mem_nhds
    · exact isOpen_Iio.preimage hF
    · simp only [Set.mem_preimage, Set.mem_Iio]; linarith
  obtain ⟨i, hi⟩ := hf.mem_nhds hmem
  simp only [Set.mem_preimage, Set.mem_Iio] at hi
  exact (ciInf_le hbd i).trans (le_of_lt hi)

/-- For a continuous real function on a topological space and a dense parametrization, the value at
any point is at most the supremum over the parametrization. -/
lemma le_iSup_of_continuous {ι X : Type*} [TopologicalSpace X]
    (f : ι → X) (hf : DenseRange f) (F : X → ℝ) (hF : Continuous F)
    (hbd : BddAbove (Set.range (F ∘ f))) (x : X) : F x ≤ ⨆ i, F (f i) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  have hmem : F ⁻¹' (Set.Ioi (F x - ε)) ∈ nhds x := by
    apply IsOpen.mem_nhds
    · exact isOpen_Ioi.preimage hF
    · simp only [Set.mem_preimage, Set.mem_Ioi]; linarith
  obtain ⟨i, hi⟩ := hf.mem_nhds hmem
  simp only [Set.mem_preimage, Set.mem_Ioi] at hi
  have h1 : F (f i) ≤ ⨆ i, F (f i) := le_ciSup hbd i
  linarith

/-- Polarization: the entries of a symmetric matrix are recovered from its quadratic form. -/
lemma entry_eq_polarization {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsSymm) (i j : Fin d) :
    M i j = ((Pi.single i 1 + Pi.single j 1) ⬝ᵥ (M *ᵥ (Pi.single i 1 + Pi.single j 1))
      - Pi.single i 1 ⬝ᵥ (M *ᵥ Pi.single i 1)
      - Pi.single j 1 ⬝ᵥ (M *ᵥ Pi.single j 1)) / 2 := by
  have hs : M j i = M i j := by simpa using congrFun (congrFun hM i) j
  simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct, Matrix.mulVec_single_one,
    single_dotProduct, one_mul]
  simp only [Matrix.col_apply]
  linarith

/-- `cubeExtendAt z L p v` equals the affine function on the vertex boundary. -/
private lemma cubeExtendAt_eq_affine {p : Fin d → ℝ} {z : Site d} {L : ℕ}
    {v : ↥(latticeCube z L) → ℝ} {x : Site d}
    (hx : x ∈ vertexBoundary z L) : cubeExtendAt z L p v x = affine p x := by
  have hV : x ∈ latticeCube z L := (Finset.mem_filter.1 hx).1
  unfold cubeExtendAt
  rw [dif_pos hV, if_pos hx]

/-- The quadratic form of `A_□` on any cube is the infimum of the Dirichlet energy over the
rational-valued admissible functions. -/
private lemma dotProduct_coarseA_eq_iInf (c : Edge d → ℝ) (z : Site d) (L : ℕ)
    (hc : ∀ e ∈ edgesOf z L, 0 < c e) (p : Fin d → ℝ) :
    p ⬝ᵥ (coarseA c z L hc *ᵥ p) =
      ⨅ r : (↥(latticeCube z L) → ℚ),
        cubeEnergy c z L (cubeExtendAt z L p fun x => (r x : ℝ)) := by
  have hA : IsLeast {E | ∃ u : Site d → ℝ,
      (∀ x ∈ vertexBoundary z L, u x = affine p x) ∧ E = cubeEnergy c z L u}
      (p ⬝ᵥ (coarseA c z L hc *ᵥ p)) := (coarseA_spec c z L hc).2 p
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun r => hA.2 ⟨cubeExtendAt z L p fun x => (r x : ℝ),
      fun x hx => cubeExtendAt_eq_affine hx, rfl⟩
  · obtain ⟨u, hu, hE⟩ := hA.1
    have hdense : DenseRange (Pi.map fun _ : ↥(latticeCube z L) =>
        (Rat.cast : ℚ → ℝ)) := DenseRange.piMap fun _ => Rat.denseRange_cast
    have hbd : BddBelow (Set.range ((fun v : ↥(latticeCube z L) → ℝ =>
        cubeEnergy c z L (cubeExtendAt z L p v)) ∘
        (Pi.map fun _ : ↥(latticeCube z L) => (Rat.cast : ℚ → ℝ)))) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨r, rfl⟩
      exact cubeEnergy_nonneg c z L hc _
    have hle := iInf_le_of_continuous _ hdense _
      (continuous_cubeEnergy_cubeExtendAt c z L p) hbd (fun x => u x.1)
    have hcongr : cubeEnergy c z L (cubeExtendAt z L p fun x => u x.1) = cubeEnergy c z L u := by
      apply cubeEnergy_congr
      intro x hxV
      unfold cubeExtendAt
      rw [dif_pos hxV]
      by_cases hb : x ∈ vertexBoundary z L
      · rw [if_pos hb]; exact (hu x hb).symm
      · rw [if_neg hb]
    rw [hcongr, ← hE] at hle
    exact hle

/-- The quadratic form of `B_□` on any cube is the supremum of the Neumann objective over the
rational-valued functions on the lattice cube. -/
private lemma dotProduct_coarseB_eq_iSup (c : Edge d → ℝ) (z : Site d) (L : ℕ)
    (hc : ∀ e ∈ edgesOf z L, 0 < c e) (q : Fin d → ℝ) :
    q ⬝ᵥ (coarseB c z L hc *ᵥ q) =
      ⨆ r : (↥(latticeCube z L) → ℚ),
        2 * (q ⬝ᵥ cubeMeanGrad z L (cubeValuesAt z L fun x => (r x : ℝ)))
          - cubeEnergy c z L (cubeValuesAt z L fun x => (r x : ℝ)) := by
  have hB : IsGreatest {E | ∃ u : Site d → ℝ,
      E = 2 * (q ⬝ᵥ cubeMeanGrad z L u) - cubeEnergy c z L u}
      (q ⬝ᵥ (coarseB c z L hc *ᵥ q)) := (coarseB_spec c z L hc).2 q
  refine le_antisymm ?_ ?_
  · obtain ⟨u, hE⟩ := hB.1
    have hdense : DenseRange (Pi.map fun _ : ↥(latticeCube z L) =>
        (Rat.cast : ℚ → ℝ)) := DenseRange.piMap fun _ => Rat.denseRange_cast
    have hbd : BddAbove (Set.range ((fun v : ↥(latticeCube z L) → ℝ =>
        2 * (q ⬝ᵥ cubeMeanGrad z L (cubeValuesAt z L v))
          - cubeEnergy c z L (cubeValuesAt z L v)) ∘
        (Pi.map fun _ : ↥(latticeCube z L) => (Rat.cast : ℚ → ℝ)))) := by
      refine ⟨q ⬝ᵥ (coarseB c z L hc *ᵥ q), ?_⟩
      rintro _ ⟨r, rfl⟩
      exact hB.2 ⟨cubeValuesAt z L fun x => (r x : ℝ), rfl⟩
    have hle := le_iSup_of_continuous _ hdense _
      (continuous_objective_cubeValuesAt c z L q) hbd (fun x => u x.1)
    have hcongr : 2 * (q ⬝ᵥ cubeMeanGrad z L (cubeValuesAt z L fun x => u x.1))
        - cubeEnergy c z L (cubeValuesAt z L fun x => u x.1)
        = 2 * (q ⬝ᵥ cubeMeanGrad z L u) - cubeEnergy c z L u := by
      apply objective_congr_of_agree_on_cube
      intro x hxV
      unfold cubeValuesAt
      rw [dif_pos hxV]
    rw [hcongr, ← hE] at hle
    exact hle
  · refine ciSup_le fun r => hB.2 ⟨cubeValuesAt z L fun x => (r x : ℝ), rfl⟩

/-- The conductance extension is a measurable function of the conductances on `□`. -/
private lemma measurable_edgeExtension_apply (z : Site d) (L : ℕ) (e : Edge d) :
    Measurable fun ξ : edgesOf z L → ℝ => edgeExtension z L ξ e := by
  unfold edgeExtension
  by_cases he : e ∈ edgesOf z L
  · simp only [dif_pos he]
    exact measurable_pi_apply (⟨e, he⟩ : edgesOf z L)
  · simp only [dif_neg he]
    exact measurable_const

/-- For a fixed value function the Dirichlet energy of the extended conductances is measurable
in the conductances on `□`. -/
private lemma measurable_cubeEnergy_edgeExtension (z : Site d) (L : ℕ) (u : Site d → ℝ) :
    Measurable fun ξ : edgesOf z L → ℝ => cubeEnergy (edgeExtension z L ξ) z L u := by
  unfold cubeEnergy
  apply Measurable.mul measurable_const
  apply Finset.measurable_sum
  intro e he
  exact (measurable_const.mul (measurable_edgeExtension_apply z L e)).mul measurable_const

/-- The set of positive conductances on the edges of `□` is measurable. -/
private lemma measurableSet_allPos (z : Site d) (L : ℕ) :
    MeasurableSet {ξ : edgesOf z L → ℝ | ∀ e, 0 < ξ e} := by
  rw [Set.setOf_forall]
  exact MeasurableSet.iInter fun e => measurableSet_lt measurable_const (measurable_pi_apply e)

/-- The quadratic form of `A_□` in the form `p ⬝ᵥ A p` is a countable infimum of measurable
functions of the conductances on `□`. -/
private lemma measurable_iInf_energy (z : Site d) (L : ℕ) (p : Fin d → ℝ) :
    Measurable fun ξ : edgesOf z L → ℝ =>
      ⨅ r : (↥(latticeCube z L) → ℚ),
        cubeEnergy (edgeExtension z L ξ) z L (cubeExtendAt z L p fun x => (r x : ℝ)) :=
  Measurable.iInf fun _ => measurable_cubeEnergy_edgeExtension z L _

/-- The supremum of the Neumann objective over rational cube values is a measurable function of
the conductances on `□`. -/
private lemma measurable_iSup_objective (z : Site d) (L : ℕ) (q : Fin d → ℝ) :
    Measurable fun ξ : edgesOf z L → ℝ =>
      ⨆ r : (↥(latticeCube z L) → ℚ),
        2 * (q ⬝ᵥ cubeMeanGrad z L (cubeValuesAt z L fun x => (r x : ℝ)))
          - cubeEnergy (edgeExtension z L ξ) z L (cubeValuesAt z L fun x => (r x : ℝ)) :=
  Measurable.iSup fun _ =>
    measurable_const.sub (measurable_cubeEnergy_edgeExtension z L _)

/-- **Measurability, the primitive form.** Each entry of `coarseAR z L` is a Borel function
of the finitely many conductances on the edges of `□`. Route: on the positive cone the entry is
the polarization (`entry_eq_polarization`, `A` is symmetric) of the quadratic forms `p ⬝ᵥ A p`,
each a countable infimum over rational competitors of energies that are measurable in the
conductances (`dotProduct_coarseA_eq_iInf`). Off the cone the value is `0`, and the cone is
measurable. The case `z = 0`, `L = 3^n` is `measurable_triadicA`. -/
theorem measurable_coarseAR (z : Site d) (L : ℕ) (i j : Fin d) :
    Measurable fun ξ : edgesOf z L → ℝ => coarseAR z L ξ i j := by
  set Q : (Fin d → ℝ) → (edgesOf z L → ℝ) → ℝ := fun p ξ =>
    ⨅ r : (↥(latticeCube z L) → ℚ),
      cubeEnergy (edgeExtension z L ξ) z L (cubeExtendAt z L p fun x => (r x : ℝ)) with hQ
  have hmeas : Measurable fun ξ : edgesOf z L → ℝ =>
      (Q (Pi.single i 1 + Pi.single j 1) ξ - Q (Pi.single i 1) ξ - Q (Pi.single j 1) ξ) / 2 :=
    (((measurable_iInf_energy z L _).sub (measurable_iInf_energy z L _)).sub
      (measurable_iInf_energy z L _)).div_const 2
  have heq : (fun ξ : edgesOf z L → ℝ => coarseAR z L ξ i j) = fun ξ =>
      if ξ ∈ {ξ : edgesOf z L → ℝ | ∀ e, 0 < ξ e} then
        (Q (Pi.single i 1 + Pi.single j 1) ξ - Q (Pi.single i 1) ξ - Q (Pi.single j 1) ξ) / 2
      else 0 := by
    funext ξ
    by_cases h : ∀ e, 0 < ξ e
    · rw [if_pos (show ξ ∈ {ξ : edgesOf z L → ℝ | ∀ e, 0 < ξ e} from h)]
      unfold coarseAR
      rw [dif_pos h]
      rw [entry_eq_polarization (coarseA_spec _ z L _).1 i j]
      simp only [hQ, dotProduct_coarseA_eq_iInf _ z L _]
      rfl
    · rw [if_neg (show ξ ∉ {ξ : edgesOf z L → ℝ | ∀ e, 0 < ξ e} from h)]
      unfold coarseAR
      rw [dif_neg h]
      rfl
  rw [heq]
  exact Measurable.ite (measurableSet_allPos z L) hmeas measurable_const

/-- **Measurability, the primitive form.** Each entry of `coarseBR z L` is a Borel function of the
finitely many conductances on the edges of `□`. Route: on the positive cone it is the
polarization of a supremum over rational competitors, and off the cone it is `0`. -/
theorem measurable_coarseBR (z : Site d) (L : ℕ) (i j : Fin d) :
    Measurable fun ξ : edgesOf z L → ℝ => coarseBR z L ξ i j := by
  set Q : (Fin d → ℝ) → (edgesOf z L → ℝ) → ℝ := fun q ξ =>
    ⨆ r : (↥(latticeCube z L) → ℚ),
      2 * (q ⬝ᵥ cubeMeanGrad z L (cubeValuesAt z L fun x => (r x : ℝ)))
        - cubeEnergy (edgeExtension z L ξ) z L (cubeValuesAt z L fun x => (r x : ℝ)) with hQ
  have hmeas : Measurable fun ξ : edgesOf z L → ℝ =>
      (Q (Pi.single i 1 + Pi.single j 1) ξ - Q (Pi.single i 1) ξ - Q (Pi.single j 1) ξ) / 2 :=
    (((measurable_iSup_objective z L _).sub (measurable_iSup_objective z L _)).sub
      (measurable_iSup_objective z L _)).div_const 2
  have heq : (fun ξ : edgesOf z L → ℝ => coarseBR z L ξ i j) = fun ξ =>
      if ξ ∈ {ξ : edgesOf z L → ℝ | ∀ e, 0 < ξ e} then
        (Q (Pi.single i 1 + Pi.single j 1) ξ - Q (Pi.single i 1) ξ - Q (Pi.single j 1) ξ) / 2
      else 0 := by
    funext ξ
    by_cases h : ∀ e, 0 < ξ e
    · rw [if_pos (show ξ ∈ {ξ : edgesOf z L → ℝ | ∀ e, 0 < ξ e} from h)]
      unfold coarseBR
      rw [dif_pos h]
      rw [entry_eq_polarization (coarseB_spec _ z L _).1 i j]
      simp only [hQ, dotProduct_coarseB_eq_iSup _ z L _]
      rfl
    · rw [if_neg (show ξ ∉ {ξ : edgesOf z L → ℝ | ∀ e, 0 < ξ e} from h)]
      unfold coarseBR
      rw [dif_neg h]
      rfl
  rw [heq]
  exact Measurable.ite (measurableSet_allPos z L) hmeas measurable_const

end LatticeHC

end
