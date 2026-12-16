import LatticeHC.Support.AppendixA.CoefficientUpper
import LatticeHC.Support.AppendixA.CoefficientUpperB
import LatticeHC.Support.AppendixA.FaceWeight
import LatticeHC.Support.AppendixA.CoarseDefs
import LatticeHC.Support.Guards.BernoulliPositive
import LatticeHC.Support.Guards.InfinitePiForall
import LatticeHC.Support.Guards.TwoPointCylinder
import LatticeHC.Support.Guards.WitnessCoarseConst

/-!
# Entry bounds and non-constancy for the witness coarse matrices

Almost sure bounds and non-constancy for the diagonal entries of the coarse-grained matrices of
the two-point witness. The witness conductances lie in `[1/2, 2]` almost surely, so by the
coefficient upper bounds (`e:coefficient-upper`) and the face-weight sum
`Σ_{e ∥ e_j} w_□(e) = L^d`, the diagonal entries of `A_{□_n}` and `B_{□_n}` are at most `2` almost
surely at every scale.

On the cylinders where every edge of `□_n` carries `2` (respectively `1/2`), which have positive
probability, `A_{□_n} = 2 • Id` (respectively `2⁻¹ • Id`), so no diagonal entry of `A_{□_n}` is
almost surely constant.

These feed the proof that the gap `δ_n = a_n − b_n⁻¹` of the witness is positive.
-/

namespace LatticeHC

open MeasureTheory LatticeProb Matrix

variable {d : ℕ}

noncomputable section

/-- The fair two-point law gives `(-∞, 2]` full measure. -/
theorem twoPointLaw_Iic_two : twoPointLaw (Set.Iic (2 : ℝ)) = 1 := by
  rw [twoPointLaw, Measure.smul_apply, Measure.add_apply]
  simp only [Measure.dirac_apply]
  rw [Set.indicator_of_mem (show (2 : ℝ) ∈ Set.Iic (2 : ℝ) by norm_num),
    Set.indicator_of_mem (show (2 : ℝ)⁻¹ ∈ Set.Iic (2 : ℝ) by norm_num)]
  simp only [Pi.one_apply, smul_eq_mul]
  rw [one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

/-- Under the witness law every conductance is at most `2`, almost surely. -/
theorem bernoulliEdgeLaw_ae_le_two :
    ∀ᵐ ω ∂(bernoulliEdgeLaw d), ∀ e : Edge d, ω e ≤ 2 := by
  simpa only [bernoulliEdgeLaw, iidEdgeLaw, Set.mem_Iic] using
    infinitePi_const_ae_forall_mem (ι := Edge d) (α := ℝ) twoPointLaw measurableSet_Iic
      twoPointLaw_Iic_two

/-- If the conductances on the cube are at most `2`, the diagonal entries of `A_□` are at most
`2` (`e:coefficient-upper`). -/
theorem coarseA_diag_le_two_of_le (c : Edge d → ℝ) (z : Site d) {L : ℕ} (hL : 1 ≤ L)
    (hc : ∀ e ∈ edgesOf z L, 0 < c e) (h2 : ∀ e ∈ edgesOf z L, c e ≤ 2) (i : Fin d) :
    coarseA c z L hc i i ≤ 2 := by
  classical
  have h := dotProduct_coarseA_le c z L hc (Pi.single i 1)
  have hLd : (0 : ℝ) < (L : ℝ) ^ d := by positivity
  have hsum : ∑ e ∈ (edgesOf z L).filter (fun e => e.2 = i), faceWeight z L e * c e ≤
      2 * (L : ℝ) ^ d := by
    calc ∑ e ∈ (edgesOf z L).filter (fun e => e.2 = i), faceWeight z L e * c e
        ≤ ∑ e ∈ (edgesOf z L).filter (fun e => e.2 = i), faceWeight z L e * 2 := by
          refine Finset.sum_le_sum fun e he => ?_
          have hw : 0 < faceWeight z L e := by unfold faceWeight; positivity
          exact mul_le_mul_of_nonneg_left (h2 e (Finset.mem_filter.1 he).1) hw.le
      _ = 2 * (L : ℝ) ^ d := by
          rw [← Finset.sum_mul, sum_faceWeight_eq z hL i, mul_comm]
  have hrhs : ∑ j, (Pi.single i (1 : ℝ) : Fin d → ℝ) j ^ 2 * (((L : ℝ) ^ d)⁻¹ *
      ∑ e ∈ (edgesOf z L).filter (fun e => e.2 = j), faceWeight z L e * c e) =
      ((L : ℝ) ^ d)⁻¹ * ∑ e ∈ (edgesOf z L).filter (fun e => e.2 = i), faceWeight z L e * c e := by
    simp [Pi.single_apply]
  rw [hrhs] at h
  have hlhs : (Pi.single i (1 : ℝ) : Fin d → ℝ) ⬝ᵥ (coarseA c z L hc *ᵥ Pi.single i 1) =
      coarseA c z L hc i i := by
    simp
  rw [hlhs] at h
  refine h.trans ?_
  calc ((L : ℝ) ^ d)⁻¹ * ∑ e ∈ (edgesOf z L).filter (fun e => e.2 = i), faceWeight z L e * c e
      ≤ ((L : ℝ) ^ d)⁻¹ * (2 * (L : ℝ) ^ d) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hLd.le)
    _ = 2 := by
        field_simp

/-- If the conductances on the cube are at least `1/2`, the diagonal entries of `B_□` are at most
`2` (`e:coefficient-upper`). -/
theorem coarseB_diag_le_two_of_half_le (c : Edge d → ℝ) (z : Site d) {L : ℕ} (hL : 1 ≤ L)
    (hc : ∀ e ∈ edgesOf z L, 0 < c e) (hh : ∀ e ∈ edgesOf z L, (2 : ℝ)⁻¹ ≤ c e) (i : Fin d) :
    coarseB c z L hc i i ≤ 2 := by
  classical
  have h := dotProduct_coarseB_le c z L hc (Pi.single i 1)
  have hLd : (0 : ℝ) < (L : ℝ) ^ d := by positivity
  have hsum : ∑ e ∈ (edgesOf z L).filter (fun e => e.2 = i), faceWeight z L e * (c e)⁻¹ ≤
      2 * (L : ℝ) ^ d := by
    calc ∑ e ∈ (edgesOf z L).filter (fun e => e.2 = i), faceWeight z L e * (c e)⁻¹
        ≤ ∑ e ∈ (edgesOf z L).filter (fun e => e.2 = i), faceWeight z L e * 2 := by
          refine Finset.sum_le_sum fun e he => ?_
          have hw : 0 < faceWeight z L e := by unfold faceWeight; positivity
          have hmem := (Finset.mem_filter.1 he).1
          exact mul_le_mul_of_nonneg_left
            (inv_le_of_inv_le₀ (by norm_num) (hh e hmem)) hw.le
      _ = 2 * (L : ℝ) ^ d := by
          rw [← Finset.sum_mul, sum_faceWeight_eq z hL i, mul_comm]
  have hrhs : ∑ j, (Pi.single i (1 : ℝ) : Fin d → ℝ) j ^ 2 * (((L : ℝ) ^ d)⁻¹ *
      ∑ e ∈ (edgesOf z L).filter (fun e => e.2 = j), faceWeight z L e * (c e)⁻¹) =
      ((L : ℝ) ^ d)⁻¹ *
        ∑ e ∈ (edgesOf z L).filter (fun e => e.2 = i), faceWeight z L e * (c e)⁻¹ := by
    simp [Pi.single_apply]
  rw [hrhs] at h
  have hlhs : (Pi.single i (1 : ℝ) : Fin d → ℝ) ⬝ᵥ (coarseB c z L hc *ᵥ Pi.single i 1) =
      coarseB c z L hc i i := by
    simp
  rw [hlhs] at h
  refine h.trans ?_
  calc ((L : ℝ) ^ d)⁻¹ *
        ∑ e ∈ (edgesOf z L).filter (fun e => e.2 = i), faceWeight z L e * (c e)⁻¹
      ≤ ((L : ℝ) ^ d)⁻¹ * (2 * (L : ℝ) ^ d) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hLd.le)
    _ = 2 := by
        field_simp

/-- The diagonal entries of `A_{□_n}` of the witness are at most `2` almost surely. -/
theorem triadicA_witness_diag_ae_le_two (n : ℕ) :
    ∀ᵐ ω ∂(bernoulliEdgeLaw d), ∀ i : Fin d,
      triadicA (witnessField d) (witnessField_pos d) n ω i i ≤ 2 := by
  filter_upwards [bernoulliEdgeLaw_ae_pos (d := d), bernoulliEdgeLaw_ae_le_two (d := d)]
    with ω hpos h2 i
  have hw : witnessField d ω = ω :=
    posMod_eq_of_mem (c := fun (ω : Edge d → ℝ) (e : Edge d) => ω e) hpos
  show coarseA (witnessField d ω) 0 (3 ^ n) (fun e _ => witnessField_pos d ω e) i i ≤ 2
  rw [coarseA_congr (fun e _ => witnessField_pos d ω e) (fun e _ => hpos e)
    (fun e _ => congrFun hw e)]
  exact coarseA_diag_le_two_of_le ω 0 (Nat.one_le_pow _ _ (by norm_num)) _
    (fun e _ => h2 e) i

/-- The diagonal entries of `B_{□_n}` of the witness are at most `2` almost surely. -/
theorem triadicB_witness_diag_ae_le_two (n : ℕ) :
    ∀ᵐ ω ∂(bernoulliEdgeLaw d), ∀ i : Fin d,
      triadicB (witnessField d) (witnessField_pos d) n ω i i ≤ 2 := by
  filter_upwards [bernoulliEdgeLaw_ae_pos (d := d), bernoulliEdgeLaw_ae_half_le (d := d)]
    with ω hpos hh i
  have hw : witnessField d ω = ω :=
    posMod_eq_of_mem (c := fun (ω : Edge d → ℝ) (e : Edge d) => ω e) hpos
  show coarseB (witnessField d ω) 0 (3 ^ n) (fun e _ => witnessField_pos d ω e) i i ≤ 2
  rw [coarseB_congr (fun e _ => witnessField_pos d ω e) (fun e _ => hpos e)
    (fun e _ => congrFun hw e)]
  exact coarseB_diag_le_two_of_half_le ω 0 (Nat.one_le_pow _ _ (by norm_num)) _
    (fun e _ => hh e) i

/-- No diagonal entry of `A_{□_n}` of the witness is almost surely constant. -/
theorem triadicA_witness_diag_not_ae_const (n : ℕ) (i : Fin d) (r : ℝ) :
    ¬ ((fun ω => triadicA (witnessField d) (witnessField_pos d) n ω i i) =ᵐ[bernoulliEdgeLaw d]
      fun _ => r) := by
  intro h
  have key : ∀ t : ℝ, 0 < t → twoPointLaw {t} = 2⁻¹ → r = t := by
    intro t htpos ht
    set S := edgesOf (0 : Site d) (3 ^ n) with hS
    set P : Set (Edge d → ℝ) := posCone fun (ω : Edge d → ℝ) (e : Edge d) => ω e with hP
    have hE : bernoulliEdgeLaw d (constCylinder S t ∩ P) ≠ 0 :=
      (bernoulliEdgeLaw_constCylinder_inter_posCone_pos S ht).ne'
    have hh : bernoulliEdgeLaw d
        {ω | triadicA (witnessField d) (witnessField_pos d) n ω i i = r}ᶜ = 0 := ae_iff.1 h
    have hne : bernoulliEdgeLaw d (constCylinder S t ∩ P ∩
        {ω | triadicA (witnessField d) (witnessField_pos d) n ω i i = r}) ≠ 0 := by
      rw [measure_inter_conull hh]
      exact hE
    obtain ⟨ω, ⟨hcyl, hpos⟩, hωr⟩ := nonempty_of_measure_ne_zero hne
    have hpos' : ∀ e, 0 < ω e := hpos
    have hA : triadicA (witnessField d) (witnessField_pos d) n ω =
        t • (1 : Matrix (Fin d) (Fin d) ℝ) :=
      coarseA_witnessField_of_const hpos' (Nat.one_le_pow _ _ (by norm_num)) htpos
        (mem_constCylinder_iff.1 hcyl)
    have hωr' : triadicA (witnessField d) (witnessField_pos d) n ω i i = r := hωr
    rw [hA, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hωr'
    exact hωr'.symm
  have h1 := key 2 (by norm_num) twoPointLaw_singleton_two
  have h2 := key 2⁻¹ (by norm_num) twoPointLaw_singleton_half
  rw [h1] at h2
  norm_num at h2

end

end LatticeHC
