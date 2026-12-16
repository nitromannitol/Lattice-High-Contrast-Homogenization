import LatticeHC.Support.AppendixA.JResponse
import LatticeHC.Support.AppendixA.OptimizerMeans
import LatticeHC.Support.AppendixA.OptimizerPair
import LatticeHC.Support.WeakNorm.CoarseGraining
import LatticeHC.Support.WeakNorm.FluxCoarseGraining
import LatticeHC.Support.WeakNorm.Multiscale
import LatticeHC.Support.WeakNorm.Nesting
import LatticeHC.Support.WeakNorm.OscConst

/-!
# The block means of the optimizer difference at one scale

For the optimizer difference `φ` on `□_n`
and the optimizer differences `φ_Q` of its subcubes of scale `k`, `blockSq_k(∇φ) ≤ 2 avg_Q|B_Q q −
p|² + 4X(avg_Q J_Q − J_□)` and `blockSq_k(c∇φ) ≤ 2 avg_Q|q − A_Q p|² + 4X'(avg_Q J_Q − J_□)`
whenever `X ≥ tr B_Q`, `X' ≥ tr A_Q`: split `φ = φ_Q − (φ_Q − φ)`, coarse-grain the harmonic
difference, and sum its energies by the additivity identity. Every right side is a function of the
coarse matrices only.
-/

open LatticeProb Matrix Finset

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- The block mean is additive in the field, in subtraction form. -/
theorem blockMean_sub_field (z : Site d) (L : ℕ) (F G : Edge d → ℝ) :
    blockMean z L (fun e => F e - G e) = blockMean z L F - blockMean z L G := by
  funext j
  simp only [blockMean, Pi.sub_apply]
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  simp only [mul_sub]

/-- The mean gradient is additive in the function, in subtraction form. -/
theorem cubeMeanGrad_sub_fun (z : Site d) (L : ℕ) (f g : Site d → ℝ) :
    cubeMeanGrad z L (fun x => f x - g x) = cubeMeanGrad z L f - cubeMeanGrad z L g := by
  rw [← blockMean_grad, ← blockMean_grad, ← blockMean_grad, ← blockMean_sub_field]
  exact congrArg (blockMean z L) (funext fun e => by ring)

/-- A vector `v` with `(q'·v)² ≤ (q'·B q') E` for every `q'` has `|v|² ≤ tr(B) E`: sum over
the coordinate vectors `q' = e_i`. -/
theorem dotProduct_self_le_trace_mul {B : Matrix (Fin d) (Fin d) ℝ} {E : ℝ} (v : Fin d → ℝ)
    (h : ∀ q' : Fin d → ℝ, (q' ⬝ᵥ v) ^ 2 ≤ (q' ⬝ᵥ (B *ᵥ q')) * E) :
    v ⬝ᵥ v ≤ B.trace * E := by
  classical
  have h1 : v ⬝ᵥ v = ∑ i, (Pi.single i (1 : ℝ) ⬝ᵥ v) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dotProduct_comm, dotProduct_single_one, sq]
  have h2 : ∀ i, Pi.single i (1 : ℝ) ⬝ᵥ (B *ᵥ Pi.single i 1) = B i i := fun i => by
    rw [dotProduct_comm, dotProduct_single_one, Matrix.mulVec_single_one]
    rfl
  rw [h1, Matrix.trace, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => by
    have := h (Pi.single i 1)
    rw [h2] at this
    exact this

/-- The squared mean gradient of any function is at most `tr B_□` times its energy. -/
theorem cubeMeanGrad_dotProduct_self_le (c : Edge d → ℝ) (z : Site d) (L : ℕ)
    (hc : ∀ e ∈ edgesOf z L, 0 < c e) (w : Site d → ℝ) :
    cubeMeanGrad z L w ⬝ᵥ cubeMeanGrad z L w ≤
      (coarseB c z L hc).trace * cubeEnergy c z L w :=
  dotProduct_self_le_trace_mul _ fun q' => sq_dotProduct_cubeMeanGrad_le c z L hc q' w

/-- The squared mean flux of a function harmonic in the interior of `□` is at most `tr A_□` times
its energy. -/
theorem blockMean_flux_dotProduct_self_le (c : Edge d → ℝ) (z : Site d) (L : ℕ)
    (hc : ∀ e ∈ edgesOf z L, 0 < c e) (w : Site d → ℝ)
    (hw : ∀ x ∈ latticeCube z L, x ∉ vertexBoundary z L → condLaplacian c w x = 0) :
    blockMean z L (fun e => c e * (w e.tgt - w e.src)) ⬝ᵥ
        blockMean z L (fun e => c e * (w e.tgt - w e.src)) ≤
      (coarseA c z L hc).trace * cubeEnergy c z L w :=
  dotProduct_self_le_trace_mul _ fun p' => sq_dotProduct_blockMean_flux_le c z L hc p' w hw

/-- **The mean gradient of a function against the optimizer difference of a cube**: for any `φ`,
`|𝒢_□(φ)|² ≤ 2|B_□ q − p|² + 2X ℰ_□(u_N − u_D − φ)` when `X ≥ tr B_□`, since
`𝒢_□(u_N − u_D) = B_□ q − p` and `|𝒢_□(w)|² ≤ tr B_□ ℰ_□(w)`. -/
theorem cubeMeanGrad_dotProduct_self_le_of_optimizer (c : Edge d → ℝ) {z : Site d} {L : ℕ}
    (hL : 1 ≤ L) (hc : ∀ e ∈ edgesOf z L, 0 < c e) {p q : Fin d → ℝ} {uN uD : Site d → ℝ}
    (h : IsOptimizerPair c z L hc p q uN uD) (φ : Site d → ℝ) {X : ℝ}
    (hX : (coarseB c z L hc).trace ≤ X) :
    cubeMeanGrad z L φ ⬝ᵥ cubeMeanGrad z L φ ≤
      2 * ((coarseB c z L hc *ᵥ q - p) ⬝ᵥ (coarseB c z L hc *ᵥ q - p)) +
        2 * X * cubeEnergy c z L (fun x => (uN x - uD x) - φ x) := by
  have hφ : (fun x => (uN x - uD x) - ((uN x - uD x) - φ x)) = φ := by
    funext x
    ring
  have hG : cubeMeanGrad z L φ =
      (coarseB c z L hc *ᵥ q - p) - cubeMeanGrad z L (fun x => (uN x - uD x) - φ x) := by
    have h1 := cubeMeanGrad_sub_fun z L (fun x => uN x - uD x)
      (fun x => (uN x - uD x) - φ x)
    rw [hφ, cubeMeanGrad_sub_fun, h.cubeMeanGrad_neumann,
      cubeMeanGrad_eq_of_boundary z hL p uD h.2.2.1] at h1
    exact h1
  rw [hG]
  refine (dotProduct_sub_self_le _ _).trans ?_
  have h1 := cubeMeanGrad_dotProduct_self_le c z L hc (fun x => (uN x - uD x) - φ x)
  have h2 := mul_le_mul_of_nonneg_right hX
    (cubeEnergy_nonneg c z L hc (fun x => (uN x - uD x) - φ x))
  linarith

/-- **The mean flux of a function against the optimizer difference of a cube**: for `φ` harmonic
in the interior of `□`, `|(c∇φ)_□|² ≤ 2|q − A_□ p|² + 2X' ℰ_□(u_N − u_D − φ)` when `X' ≥ tr A_□`,
since `(c∇(u_N − u_D))_□ = q − A_□ p` and the difference `u_N − u_D − φ` is harmonic in the
interior, so `|(c∇w)_□|² ≤ tr A_□ ℰ_□(w)`. -/
theorem blockMean_flux_dotProduct_self_le_of_optimizer (c : Edge d → ℝ) {z : Site d} {L : ℕ}
    (hL : 1 ≤ L) (hc : ∀ e ∈ edgesOf z L, 0 < c e) {p q : Fin d → ℝ} {uN uD : Site d → ℝ}
    (h : IsOptimizerPair c z L hc p q uN uD) (φ : Site d → ℝ)
    (hφ : ∀ x ∈ latticeCube z L, x ∉ vertexBoundary z L → condLaplacian c φ x = 0) {X' : ℝ}
    (hX : (coarseA c z L hc).trace ≤ X') :
    blockMean z L (fun e => c e * (φ e.tgt - φ e.src)) ⬝ᵥ
        blockMean z L (fun e => c e * (φ e.tgt - φ e.src)) ≤
      2 * ((q - coarseA c z L hc *ᵥ p) ⬝ᵥ (q - coarseA c z L hc *ᵥ p)) +
        2 * X' * cubeEnergy c z L (fun x => (uN x - uD x) - φ x) := by
  have hw : ∀ x ∈ latticeCube z L, x ∉ vertexBoundary z L →
      condLaplacian c (fun x => (uN x - uD x) - φ x) x = 0 := fun x hx hxb => by
    rw [condLaplacian_sub, h.condLaplacian_eq_zero hL x hx hxb, hφ x hx hxb, sub_zero]
  have hfl : (fun e : Edge d => c e * (φ e.tgt - φ e.src)) = fun e : Edge d =>
      ((c e * (uN e.tgt - uN e.src)) - (c e * (uD e.tgt - uD e.src))) -
        c e * (((uN e.tgt - uD e.tgt) - φ e.tgt) - ((uN e.src - uD e.src) - φ e.src)) := by
    funext e
    ring
  have hG : blockMean z L (fun e => c e * (φ e.tgt - φ e.src)) =
      (q - coarseA c z L hc *ᵥ p) - blockMean z L (fun e =>
        c e * (((uN e.tgt - uD e.tgt) - φ e.tgt) - ((uN e.src - uD e.src) - φ e.src))) := by
    rw [hfl, blockMean_sub_field, blockMean_sub_field, blockMean_flux_neumann c z hL q uN h.1,
      h.blockMean_flux_dirichlet]
  rw [hG]
  refine (dotProduct_sub_self_le _ _).trans ?_
  have h1 := blockMean_flux_dotProduct_self_le c z L hc (fun x => (uN x - uD x) - φ x) hw
  have h2 := mul_le_mul_of_nonneg_right hX
    (cubeEnergy_nonneg c z L hc (fun x => (uN x - uD x) - φ x))
  linarith

/-- **The additivity identity for the optimizer differences**: on `Z + {0, …, m N}^d` with children
`Z + m y + {0, …, m}^d`, `avg_y ℰ_y(φ_y − φ) = 2(avg_y J_y − J_□)` where `φ = u_N − u_D` and
`φ_y = u_N,y − u_D,y` are the optimizer differences of the cube and its children. -/
theorem avg_cubeEnergy_sub_optimizer_eq (c : Edge d → ℝ) (hc : ∀ e, 0 < c e) (Z : Site d)
    (m N L : ℕ) (hL : m * N = L) (hm : 1 ≤ m) (hN : 1 ≤ N) (p q : Fin d → ℝ)
    (uN uD : Site d → ℝ) (huv : IsOptimizerPair c Z L (fun e _ => hc e) p q uN uD)
    (uNc uDc : (Fin d → ℕ) → Site d → ℝ)
    (huvc : ∀ y, IsOptimizerPair c (Z + fun i => (m : ℤ) * (y i : ℤ)) m (fun e _ => hc e) p q
      (uNc y) (uDc y)) :
    ((N : ℝ) ^ d)⁻¹ * ∑ y ∈ Fintype.piFinset (fun _ : Fin d => Finset.range N),
        cubeEnergy c (Z + fun i => (m : ℤ) * (y i : ℤ)) m
          (fun x => (uNc y x - uDc y x) - (uN x - uD x)) =
      2 * (((N : ℝ) ^ d)⁻¹ * ∑ y ∈ Fintype.piFinset (fun _ : Fin d => Finset.range N),
          jValue c (Z + fun i => (m : ℤ) * (y i : ℤ)) m (fun e _ => hc e) p q -
        jValue c Z L (fun e _ => hc e) p q) := by
  subst hL
  have hmN : 1 ≤ m * N := Nat.mul_pos hm hN
  have hadd := avg_jFunctional_sub_eq c Z m N hm hN p q (fun x => uN x - uD x)
    (fun y x => uNc y x - uDc y x) (huv.condLaplacian_eq_zero hmN)
    (fun y x hx hxb => (huvc y).condLaplacian_eq_zero hm x hx hxb)
    (fun y v hv => (huvc y).critical v hv)
  have hJ : ∀ y, jFunctional c (Z + fun i => (m : ℤ) * (y i : ℤ)) m p q
      (fun x => uNc y x - uDc y x) =
      jValue c (Z + fun i => (m : ℤ) * (y i : ℤ)) m (fun e _ => hc e) p q := fun y =>
    (huvc y).jFunctional_eq hm
  simp only [hJ, huv.jFunctional_eq hmN, ← Finset.sum_div] at hadd
  linarith

/-- **The block means of the optimizer difference at one scale**: let `φ = u_N − u_D` be the
optimizer difference on `□_n = {0, …, 3^n}^d` and `φ_Q` those of its subcubes `Q` of scale `k ≤ n`.
If `X ≥ tr B_Q` and `X' ≥ tr A_Q` for every `Q`, then
`blockSq_k(∇φ) ≤ 2 avg_Q |B_Q q − p|² + 4X(avg_Q J_Q − J_□)` and
`blockSq_k(c∇φ) ≤ 2 avg_Q |q − A_Q p|² + 4X'(avg_Q J_Q − J_□)`: on each `Q` split
`φ = φ_Q − (φ_Q − φ)`, use the mean gradient `B_Q q − p` and mean flux `q − A_Q p` of `φ_Q`,
coarse-grain `φ_Q − φ` (harmonic in the interior of `Q`) by `tr B_Q` resp. `tr A_Q` times its
energy, and sum the energies by the additivity identity. -/
theorem blockSq_optimizer_le (c : Edge d → ℝ) (hc : ∀ e, 0 < c e) {n k : ℕ} (hkn : k ≤ n)
    (p q : Fin d → ℝ) (uN uD : Site d → ℝ)
    (huv : IsOptimizerPair c 0 (3 ^ n) (fun e _ => hc e) p q uN uD)
    (uNc uDc : (Fin d → ℕ) → Site d → ℝ)
    (huvc : ∀ y, IsOptimizerPair c (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc e) p q
      (uNc y) (uDc y))
    (X X' : ℝ)
    (hX : ∀ y ∈ triadicIndex d (n - k),
      (coarseB c (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc e)).trace ≤ X)
    (hX' : ∀ y ∈ triadicIndex d (n - k),
      (coarseA c (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc e)).trace ≤ X') :
    blockSq 0 n k (fun e => (uN e.tgt - uD e.tgt) - (uN e.src - uD e.src)) ≤
        2 * (((triadicIndex d (n - k)).card : ℝ)⁻¹ * ∑ y ∈ triadicIndex d (n - k),
          (coarseB c (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc e) *ᵥ q - p) ⬝ᵥ
            (coarseB c (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc e) *ᵥ q - p)) +
          4 * X * (((triadicIndex d (n - k)).card : ℝ)⁻¹ * ∑ y ∈ triadicIndex d (n - k),
              jValue c (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc e) p q -
            jValue c 0 (3 ^ n) (fun e _ => hc e) p q) ∧
      blockSq 0 n k (fun e => c e * ((uN e.tgt - uD e.tgt) - (uN e.src - uD e.src))) ≤
        2 * (((triadicIndex d (n - k)).card : ℝ)⁻¹ * ∑ y ∈ triadicIndex d (n - k),
          (q - coarseA c (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc e) *ᵥ p) ⬝ᵥ
            (q - coarseA c (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc e) *ᵥ p)) +
          4 * X' * (((triadicIndex d (n - k)).card : ℝ)⁻¹ * ∑ y ∈ triadicIndex d (n - k),
              jValue c (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc e) p q -
            jValue c 0 (3 ^ n) (fun e _ => hc e) p q) := by
  classical
  have hm : 1 ≤ 3 ^ k := Nat.one_le_pow _ _ (by norm_num)
  have hN : 1 ≤ 3 ^ (n - k) := Nat.one_le_pow _ _ (by norm_num)
  have hn : 1 ≤ 3 ^ n := Nat.one_le_pow _ _ (by norm_num)
  have hmN : 3 ^ k * 3 ^ (n - k) = 3 ^ n := by rw [← pow_add, Nat.add_sub_cancel' hkn]
  have hcard : ((triadicIndex d (n - k)).card : ℝ)⁻¹ = (((3 ^ (n - k) : ℕ) : ℝ) ^ d)⁻¹ := by
    have : (triadicIndex d (n - k)).card = (3 ^ (n - k)) ^ d := by
      simp [triadicIndex, Fintype.card_piFinset]
    rw [this, Nat.cast_pow]
  have hE : ((triadicIndex d (n - k)).card : ℝ)⁻¹ * ∑ y ∈ triadicIndex d (n - k),
        cubeEnergy c (triadicCorner 0 k y) (3 ^ k)
          (fun x => (uNc y x - uDc y x) - (uN x - uD x)) =
      2 * (((triadicIndex d (n - k)).card : ℝ)⁻¹ * ∑ y ∈ triadicIndex d (n - k),
          jValue c (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc e) p q -
        jValue c 0 (3 ^ n) (fun e _ => hc e) p q) := by
    rw [hcard]
    exact avg_cubeEnergy_sub_optimizer_eq c hc 0 (3 ^ k) (3 ^ (n - k)) (3 ^ n) hmN hm hN
      p q uN uD huv uNc uDc huvc
  have hK : 0 ≤ ((triadicIndex d (n - k)).card : ℝ)⁻¹ := by positivity
  constructor
  · unfold blockSq blockPair
    have hpt : ∀ y ∈ triadicIndex d (n - k),
        blockMean (triadicCorner 0 k y) (3 ^ k)
            (fun e => (uN e.tgt - uD e.tgt) - (uN e.src - uD e.src)) ⬝ᵥ
          blockMean (triadicCorner 0 k y) (3 ^ k)
            (fun e => (uN e.tgt - uD e.tgt) - (uN e.src - uD e.src)) ≤
        2 * ((coarseB c (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc e) *ᵥ q - p) ⬝ᵥ
            (coarseB c (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc e) *ᵥ q - p)) +
          2 * X * cubeEnergy c (triadicCorner 0 k y) (3 ^ k)
            (fun x => (uNc y x - uDc y x) - (uN x - uD x)) := fun y hy =>
      cubeMeanGrad_dotProduct_self_le_of_optimizer c hm (fun e _ => hc e) (huvc y)
        (fun x => uN x - uD x) (hX y hy)
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) hK).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    linear_combination (2 * X) * hE
  · unfold blockSq blockPair
    have hφ : ∀ y ∈ triadicIndex d (n - k), ∀ x ∈ latticeCube (triadicCorner 0 k y) (3 ^ k),
        x ∉ vertexBoundary (triadicCorner 0 k y) (3 ^ k) →
          condLaplacian c (fun x => uN x - uD x) x = 0 := fun y hy x hx hxb => by
      have hsub : latticeCube (triadicCorner 0 k y) (3 ^ k) ⊆ latticeCube 0 (3 ^ n) := by
        rw [← hmN]
        exact latticeCube_subdivision_child_subset 0 (3 ^ k) (3 ^ (n - k)) hy
      exact huv.condLaplacian_eq_zero hn x (hsub hx) (not_mem_vertexBoundary_of_subset hsub hx hxb)
    have hpt : ∀ y ∈ triadicIndex d (n - k),
        blockMean (triadicCorner 0 k y) (3 ^ k)
            (fun e => c e * ((uN e.tgt - uD e.tgt) - (uN e.src - uD e.src))) ⬝ᵥ
          blockMean (triadicCorner 0 k y) (3 ^ k)
            (fun e => c e * ((uN e.tgt - uD e.tgt) - (uN e.src - uD e.src))) ≤
        2 * ((q - coarseA c (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc e) *ᵥ p) ⬝ᵥ
            (q - coarseA c (triadicCorner 0 k y) (3 ^ k) (fun e _ => hc e) *ᵥ p)) +
          2 * X' * cubeEnergy c (triadicCorner 0 k y) (3 ^ k)
            (fun x => (uNc y x - uDc y x) - (uN x - uD x)) := fun y hy =>
      blockMean_flux_dotProduct_self_le_of_optimizer c hm (fun e _ => hc e) (huvc y)
        (fun x => uN x - uD x) (hφ y hy) (hX' y hy)
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) hK).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    linear_combination (2 * X') * hE

end LatticeHC

end
