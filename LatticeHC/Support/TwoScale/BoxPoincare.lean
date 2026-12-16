import LatticeHC.Support.Analysis.LocalCorrector
import LatticeHC.Support.TwoScale.BracketGap

/-!
# The weighted Poincaré inequality on the box

Step 4 of the proof of `e:general-dirichlet` and `e:general-bracket`: every `h` vanishing
outside the box satisfies
`‖h‖²_{L,m} ≤ C ‖m‖_{2d,□} ‖ν‖_{2d,□} ℰ_L(h)`, by the local corrector inequality on
`{0, …, L}^d`.
-/

open LatticeProb

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- **The weighted Poincaré inequality on the box** (Step 4 of the proof of `e:general-dirichlet`
and `e:general-bracket`): there is `C(d)` such that every `h` vanishing outside `openBox d L`
satisfies `‖h‖²_{L,m} = L^{−d} Σ_{x ∈ box} m h² ≤ C ‖m‖_{2d,□} ‖ν‖_{2d,□} ℰ_L(h)`
with `□ = {0, …, L}^d` and `ℰ_L(h) = L² L^{−d} Σ_{x ∈ □} Σ_j c (∇_j h)²` (`local_corrector` on `□`,
and `L^{−d} |□| ≤ 2^d`). -/
theorem exists_box_weighted_poincare (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : Edge d → ℝ), (∀ e, 0 < c e) → ∀ (m : Site d → ℝ), (∀ x, 0 ≤ m x) →
      ∀ (L : ℕ), 1 ≤ L → ∀ h : Site d → ℝ, (∀ x, x ∉ openBox d L → h x = 0) →
        ENNReal.ofReal (((L : ℝ) ^ d)⁻¹ * ∑ x ∈ openBox d L, m x * h x ^ 2) ≤
          ENNReal.ofReal C *
            localNorm (2 * d) (latticeCube (0 : Site d) L) (fun x => ENNReal.ofReal (m x)) *
            localNorm (2 * d) (latticeCube (0 : Site d) L) (nuField c) *
            ENNReal.ofReal ((L : ℝ) ^ 2 * (((L : ℝ) ^ d)⁻¹ *
              ∑ x ∈ latticeCube (0 : Site d) L, ∑ j : Fin d,
                c (x, j) * (h (x + unit j) - h x) ^ 2)) := by
  obtain ⟨C₀, hC₀, hC⟩ := local_corrector hd
  refine ⟨2 ^ d * C₀, by positivity, ?_⟩
  intro c hc m hm L hL h hh
  have hb : ∀ x ∈ vertexBoundary (0 : Site d) L, h x = 0 := fun x hx =>
    hh x fun hxo =>
      ((mem_openBox_iff_mem_latticeCube_not_mem_vertexBoundary L x).1 hxo).2 hx
  have hLC := hC c hc m hm 0 L hL h hb
  have hEn : cubeEnergy c 0 L h = ((L : ℝ) ^ d)⁻¹ * ∑ x ∈ latticeCube (0 : Site d) L,
      ∑ j : Fin d, c (x, j) * (h (x + unit j) - h x) ^ 2 := by
    rw [← cubeAvg_sq_gradient_eq_sum_latticeCube c L h hh]
    simp only [cubeEnergy, cubeAvg, mul_assoc]
  have hsum : ∑ x ∈ openBox d L, m x * h x ^ 2 = ∑ x ∈ latticeCube (0 : Site d) L, m x * h x ^ 2 :=
    Finset.sum_subset (fun x hx => mem_latticeCube_of_mem_openBox hx)
      (fun x _ hx => by simp [hh x hx])
  have hS : 0 ≤ ∑ x ∈ latticeCube (0 : Site d) L, m x * h x ^ 2 :=
    Finset.sum_nonneg fun x _ => mul_nonneg (hm x) (sq_nonneg _)
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hcard : ((latticeCube (0 : Site d) L).card : ℝ) = ((L : ℝ) + 1) ^ d := by
    rw [latticeCube, card_qbox]
    push_cast
    ring
  have hcardpos : (0 : ℝ) < ((latticeCube (0 : Site d) L).card : ℝ) := by
    rw [hcard]; positivity
  have havg : avg (latticeCube (0 : Site d) L) (fun x => ENNReal.ofReal (m x * h x ^ 2)) =
      ENNReal.ofReal (((latticeCube (0 : Site d) L).card : ℝ)⁻¹ *
        ∑ x ∈ latticeCube (0 : Site d) L, m x * h x ^ 2) := by
    rw [avg, ENNReal.ofReal_mul (inv_nonneg.2 hcardpos.le),
      ENNReal.ofReal_sum_of_nonneg fun x _ => mul_nonneg (hm x) (sq_nonneg _),
      ENNReal.ofReal_inv_of_pos hcardpos, ENNReal.ofReal_natCast]
  have h1 : ENNReal.ofReal (((L : ℝ) ^ d)⁻¹ * ∑ x ∈ openBox d L, m x * h x ^ 2) ≤
      ENNReal.ofReal (2 ^ d) *
        avg (latticeCube (0 : Site d) L) (fun x => ENNReal.ofReal (m x * h x ^ 2)) := by
    rw [havg, ← ENNReal.ofReal_mul (by positivity), hsum]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hS
    rw [hcard, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : ((L : ℝ) + 1) ≤ 2 * L := by
      have : (1 : ℝ) ≤ L := by exact_mod_cast hL
      linarith
    calc 1 * ((L : ℝ) + 1) ^ d ≤ (2 * L) ^ d := by
          rw [one_mul]; exact pow_le_pow_left₀ (by positivity) this d
      _ = 2 ^ d * (L : ℝ) ^ d := mul_pow _ _ _
  refine h1.trans ?_
  refine (mul_le_mul_right hLC _).trans ?_
  rw [← hEn, ENNReal.ofReal_mul (show (0 : ℝ) ≤ (L : ℝ) ^ 2 by positivity),
    ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 ^ d by positivity), ENNReal.ofReal_mul hC₀]
  exact le_of_eq (by ring)

end LatticeHC

end
