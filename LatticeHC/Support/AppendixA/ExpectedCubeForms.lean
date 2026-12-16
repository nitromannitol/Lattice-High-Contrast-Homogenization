import LatticeHC.Support.AppendixA.CoarseDefs
import LatticeHC.Support.AppendixA.FaceWeight

/-!
# Expected quadratic forms on cubes

The expected energy of the corrected field on a cube is the quadratic form of the effective
conductivity, by stationarity (`l:diffusivity`).
-/

universe u

open MeasureTheory ProbabilityTheory Filter Topology LatticeProb Matrix
open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace LatticeHC

variable {d : ℕ}

/-- Composing with a measure-preserving shift `τ_x` does not change the expectation. -/
private lemma integral_act {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (τ : LatticeAction d μ) (x : Site d) {Φ : Ω → ℝ} (hΦ : Integrable Φ μ) :
    ∫ ω, Φ (τ.act x ω) ∂μ = ∫ ω, Φ ω ∂μ := by
  have h := integral_map (μ := μ) (τ.measurable_act x).aemeasurable (f := Φ)
    (by rw [τ.map_act x]; exact hΦ.aestronglyMeasurable)
  rw [τ.map_act x] at h
  exact h.symm

/-- If each edge quantity `ψ_e` is almost surely `Φ_{j(e)}(τ_x ω)` for an integrable `Φ_j`, then
the face-weighted average of the `ψ_e` over the edges of the cube `{0,…,L}^d` is integrable, with
expectation `Σ_j E Φ_j`, since the face weights of the edges of a fixed direction sum to `L^d`. -/
private lemma integrable_integral_cubeSum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (τ : LatticeAction d μ) {Φ : Fin d → Ω → ℝ} (hΦ : ∀ j, Integrable (Φ j) μ)
    {ψ : Edge d → Ω → ℝ} (hψ : ∀ e : Edge d, ψ e =ᵐ[μ] fun ω => Φ e.2 (τ.act e.1 ω))
    {L : ℕ} (hL : 1 ≤ L) :
    Integrable (fun ω => ((L : ℝ) ^ d)⁻¹ * ∑ e ∈ edgesOf 0 L, faceWeight 0 L e * ψ e ω) μ ∧
      ∫ ω, ((L : ℝ) ^ d)⁻¹ * ∑ e ∈ edgesOf 0 L, faceWeight 0 L e * ψ e ω ∂μ =
        ∑ j, ∫ ω, Φ j ω ∂μ := by
  have hcomp : ∀ e : Edge d, Integrable (fun ω => Φ e.2 (τ.act e.1 ω)) μ := fun e =>
    (MeasurePreserving.integrable_comp_of_integrable
      (⟨τ.measurable_act e.1, τ.map_act e.1⟩ : MeasurePreserving (τ.act e.1) μ μ) (hΦ e.2))
  have hint : ∀ e : Edge d, Integrable (ψ e) μ := fun e => (hcomp e).congr (hψ e).symm
  have hLd : ((L : ℝ) ^ d) ≠ 0 := pow_ne_zero _ (by positivity)
  refine ⟨(integrable_finsetSum _ fun e _ => (hint e).const_mul _).const_mul _, ?_⟩
  rw [integral_const_mul, integral_finsetSum _ fun e _ => (hint e).const_mul _]
  have hE : ∀ e ∈ edgesOf 0 L, ∫ ω, faceWeight 0 L e * ψ e ω ∂μ =
      faceWeight 0 L e * ∫ ω, Φ e.2 ω ∂μ := fun e _ => by
    rw [integral_const_mul, integral_congr_ae (hψ e), integral_act τ e.1 (hΦ e.2)]
  rw [Finset.sum_congr rfl hE, ← Finset.sum_fiberwise (edgesOf 0 L) Prod.snd]
  have hj : ∀ j : Fin d, ∑ e ∈ (edgesOf 0 L).filter (fun e => e.2 = j),
      faceWeight 0 L e * ∫ ω, Φ e.2 ω ∂μ = (L : ℝ) ^ d * ∫ ω, Φ j ω ∂μ := fun j => by
    rw [← sum_faceWeight_eq 0 hL j, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [(Finset.mem_filter.1 he).2]
  rw [Finset.sum_congr rfl fun j _ => hj j, ← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ hLd,
    one_mul]

/-- **Expected cube forms of the harmonic coordinate.** Let `F` be a stationary-gradient
field (integrable `c_{0,j}F_j²`, `c_{0,j}F_j`, `F_j`) and `v` a potential with
`v(x + e_j) - v(x) = F_j(τ_x ω)` almost surely. For every cube `{0,…,L}^d`, `L ≥ 1`, the energy
`ℰ_□(v)`, the pairing `ℰ_□(p·x, v)` and `q·𝒢_□(v)` are integrable, with expectations
`Σ_j E c_{0,j}F_j²`, `Σ_j p_j E c_{0,j}F_j` and `Σ_j q_j E F_j`. Route: almost surely
`∇v(e) = F_{j(e)}(τ_{e.1} ω)` for all (countably many) edges; `c ω (x, j) = c (τ_x ω) (0, j)`
(`IsStationary`) and `map_act` (`integral_map`) give `E c_e F_{j}(τ_xω)^k = E c_{0,j}F_j^k`; then
`Σ_{e ∥ e_j} w_□(e) = L^d` (`sum_faceWeight_eq`). -/
theorem expected_cube_forms {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (τ : LatticeAction d μ) {c : Ω → Edge d → ℝ}
     (hst : IsStationary τ c) {F : Ω → Fin d → ℝ}
    (hF1 : ∀ j, Integrable (fun ω => c ω (0, j) * F ω j ^ 2) μ)
    (hF2 : ∀ j, Integrable (fun ω => c ω (0, j) * F ω j) μ)
    (hF3 : ∀ j, Integrable (fun ω => F ω j) μ) {v : Ω → Site d → ℝ}
    (hv : ∀ᵐ ω ∂μ, ∀ (x : Site d) (j : Fin d), v ω (x + unit j) - v ω x = F (τ.act x ω) j)
    {L : ℕ} (hL : 1 ≤ L) (p q : Fin d → ℝ) :
    Integrable (fun ω => cubeEnergy (c ω) 0 L (v ω)) μ ∧
      Integrable (fun ω => cubeBilin (c ω) 0 L (affine p) (v ω)) μ ∧
      Integrable (fun ω => q ⬝ᵥ cubeMeanGrad 0 L (v ω)) μ ∧
      ∫ ω, cubeEnergy (c ω) 0 L (v ω) ∂μ = ∑ j, ∫ ω, c ω (0, j) * F ω j ^ 2 ∂μ ∧
      ∫ ω, cubeBilin (c ω) 0 L (affine p) (v ω) ∂μ = ∑ j, p j * ∫ ω, c ω (0, j) * F ω j ∂μ ∧
      ∫ ω, q ⬝ᵥ cubeMeanGrad 0 L (v ω) ∂μ = ∑ j, q j * ∫ ω, F ω j ∂μ := by
  -- stationarity transports the conductance of every edge to the origin
  have hcst : ∀ e : Edge d, (fun ω => c ω e) =ᵐ[μ] fun ω => c (τ.act e.1 ω) (0, e.2) := by
    rintro ⟨x, j⟩
    simpa using hst x (0, j)
  -- energy
  obtain ⟨hI1, hV1⟩ := integrable_integral_cubeSum (d := d) (μ := μ) τ (L := L) (hL := hL)
    (Φ := fun j ω => c ω (0, j) * F ω j ^ 2) (hΦ := hF1)
    (ψ := fun e ω => c ω e * F (τ.act e.1 ω) e.2 ^ 2) (hψ := fun e => by
      filter_upwards [hcst e] with ω hω
      simp only [hω])
  have hE : (fun ω => cubeEnergy (c ω) 0 L (v ω)) =ᵐ[μ] fun ω => ((L : ℝ) ^ d)⁻¹ *
      ∑ e ∈ edgesOf 0 L, faceWeight 0 L e * (c ω e * F (τ.act e.1 ω) e.2 ^ 2) := by
    filter_upwards [hv] with ω hω
    unfold cubeEnergy
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    have h := hω e.1 e.2
    simp only [Edge.tgt, Edge.src]
    rw [h]
    ring
  -- pairing with a linear function
  obtain ⟨hI2, hV2⟩ := integrable_integral_cubeSum (d := d) (μ := μ) τ (L := L) (hL := hL)
    (Φ := fun j ω => p j * (c ω (0, j) * F ω j)) (hΦ := fun j => (hF2 j).const_mul (p j))
    (ψ := fun e ω => c ω e * (p e.2 * F (τ.act e.1 ω) e.2)) (hψ := fun e => by
      filter_upwards [hcst e] with ω hω
      simp only [hω]
      ring)
  have hB : (fun ω => cubeBilin (c ω) 0 L (affine p) (v ω)) =ᵐ[μ] fun ω => ((L : ℝ) ^ d)⁻¹ *
      ∑ e ∈ edgesOf 0 L, faceWeight 0 L e * (c ω e * (p e.2 * F (τ.act e.1 ω) e.2)) := by
    filter_upwards [hv] with ω hω
    unfold cubeBilin
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    have h := hω e.1 e.2
    have h2 := affine_add_unit p e.1 e.2
    simp only [Edge.tgt, Edge.src]
    rw [h, h2]
    ring
  -- pairing of the mean gradient
  obtain ⟨hI3, hV3⟩ := integrable_integral_cubeSum (d := d) (μ := μ) τ (L := L) (hL := hL)
    (Φ := fun j ω => q j * F ω j) (hΦ := fun j => (hF3 j).const_mul (q j))
    (ψ := fun e ω => q e.2 * F (τ.act e.1 ω) e.2)
    (hψ := fun e => Filter.Eventually.of_forall fun ω => rfl)
  have hG : (fun ω => q ⬝ᵥ cubeMeanGrad 0 L (v ω)) =ᵐ[μ] fun ω => ((L : ℝ) ^ d)⁻¹ *
      ∑ e ∈ edgesOf 0 L, faceWeight 0 L e * (q e.2 * F (τ.act e.1 ω) e.2) := by
    filter_upwards [hv] with ω hω
    rw [← Finset.sum_fiberwise (edgesOf 0 L) Prod.snd, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [cubeMeanGrad]
    rw [mul_left_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun e he => ?_
    have h := hω e.1 e.2
    have hj : e.2 = j := (Finset.mem_filter.1 he).2
    simp only [Edge.tgt, Edge.src]
    rw [h, hj]
    ring
  refine ⟨hI1.congr hE.symm, hI2.congr hB.symm, hI3.congr hG.symm, ?_, ?_, ?_⟩
  · rw [integral_congr_ae hE, hV1]
  · rw [integral_congr_ae hB, hV2]
    exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
  · rw [integral_congr_ae hG, hV3]
    exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _

end LatticeHC

end
