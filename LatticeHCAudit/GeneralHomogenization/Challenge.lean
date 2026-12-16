import Mathlib

/-!
# General homogenization: comparator challenge

Mathlib-only comparator challenge for the general homogenization theorem `t:general`
(Theorem A.1), the main theorem of Appendix A of *Quantitative
homogenization of the vertex-reinforced walk*.  The library's frozen statement
is `LatticeHC.Frozen.general_homogenization` in `LatticeHC/Frozen/GeneralHomogenization.lean`.

This file imports only `Mathlib`, no repository module, and rebuilds from Mathlib primitives
every definition needed to read the theorem: the lattice `Site d = Fin d → ℤ`, its edges and open
boxes, the lattice symmetries and the finite range of dependence, the operator `L_c` and its
Dirichlet Green function, the hypotheses (H1)–(H3), the measure-preserving action of `ℤ^d` and the
effective conductivity `A_*` of stationary conductances, the continuum objects (the `C³` norm and
the inverse `(−DΔ_Q)⁻¹` of the Dirichlet Laplacian on the unit cube), the test functions
`C_c^∞(Q)`, and the cited interior Schauder estimate `SchauderInterior`.  The definitions are
statement-level copies of the repository's, token for token; the lemmas that the definition of
`effConductivity` uses are copied with them.  The sole intentional `sorry` is the proof of the
final theorem.

The vocabulary between `VOCABULARY-BEGIN` and `VOCABULARY-END` is copied verbatim into
`SolutionBasic.lean`; the two must stay byte-identical so that the comparator's
constant-by-constant closure check passes.
-/

namespace LatticeHC
namespace StatementAudit
namespace GeneralHomogenization

-- VOCABULARY-BEGIN
/-! ## The lattice `ℤ^d` and its norms
(`LatticeProb/Site.lean`, `LatticeProb/Walk/Shells.lean`, `LatticeProb/Walk/Ball.lean`) -/

/-- A site of the lattice `ℤ^d`. -/
abbrev Site (d : ℕ) : Type := Fin d → ℤ

/-- The unit vector in direction `i`. -/
def unit {d : ℕ} (i : Fin d) : Site d := Pi.single i 1

section

noncomputable section

variable {d : ℕ}

/-- The sup-norm of a lattice site, `|x|_∞ = max_i |x_i|`. -/
def supNorm {d : ℕ} (x : Site d) : ℕ := Finset.univ.sup fun i => (x i).natAbs

/-- The Euclidean norm `|x|` of a lattice site. -/
def euclidNorm {d : ℕ} (x : Site d) : ℝ := Real.sqrt (∑ i : Fin d, ((x i : ℤ) : ℝ) ^ 2)

end

end

/-! ## Edges and boxes (`LatticeHC/Model/Lattice.lean`) -/

section

noncomputable section

variable {d : ℕ}

/-- The open box `U_L = (0, L)^d ∩ ℤ^d` (§1.1). -/
def openBox (d L : ℕ) : Finset (Site d) :=
  Fintype.piFinset fun _ : Fin d => Finset.Ioo (0 : ℤ) (L : ℤ)

/-- An oriented nearest-neighbour edge: `(x, j)` is the edge `{x, x + e_j}`, oriented from `x` to
`x + e_j` (§4.1). -/
abbrev Edge (d : ℕ) := Site d × Fin d

/-- The initial endpoint `x` of the edge `(x, j)`. -/
def Edge.src (e : Edge d) : Site d := e.1

/-- The final endpoint `x + e_j` of the edge `(x, j)`. -/
def Edge.tgt (e : Edge d) : Site d := e.1 + unit e.2

/-- The embedding of `ℤ^d` in `EuclideanSpace ℝ (Fin d)`. -/
def toEuc (x : Site d) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i => ((x i : ℤ) : ℝ)

end

end

/-! ## Lattice symmetries and range of dependence (`LatticeHC/Model/Symmetry.lean`) -/

section

open MeasureTheory ProbabilityTheory

noncomputable section

variable {d : ℕ}

/-- The shift `(τ_x c)_e = c_{x+e}` of a field of edges. -/
def shiftEdgeField {α : Type*} (x : Site d) (c : Edge d → α) : Edge d → α :=
  fun e => c (x + e.1, e.2)

/-- A law on fields of edges is invariant under the translations of `ℤ^d`. -/
def IsEdgeShiftStationary {α : Type*} [MeasurableSpace α] (ν : Measure (Edge d → α)) : Prop :=
  ∀ x : Site d, ν.map (shiftEdgeField x) = ν

/-- The action of a permutation `σ` of the coordinates on sites: `(σ x)_{σ i} = x_i`. -/
def permuteSite (σ : Equiv.Perm (Fin d)) (x : Site d) : Site d := fun i => x (σ.symm i)

/-- The action of a permutation of the coordinates on edges: `{x, x+e_j} ↦ {σx, σx+e_{σj}}`. -/
def permuteEdge (σ : Equiv.Perm (Fin d)) (e : Edge d) : Edge d := (permuteSite σ e.1, σ e.2)

/-- The reflection of sites in coordinate `k`. -/
def reflectSite (k : Fin d) (x : Site d) : Site d := fun i => if i = k then -x i else x i

/-- The reflection of edges in coordinate `k`: `{x, x+e_j} ↦ {r_k x, r_k x+e_j}` for `j ≠ k`, and
`{x, x+e_k} ↦ {r_k x - e_k, r_k x}`. -/
def reflectEdge (k : Fin d) (e : Edge d) : Edge d :=
  if e.2 = k then (reflectSite k e.1 - unit k, k) else (reflectSite k e.1, e.2)

/-- A law on fields of edges is invariant under the coordinate permutations and reflections of
`ℤ^d`. -/
def IsPointSymmetric {α : Type*} [MeasurableSpace α] (ν : Measure (Edge d → α)) : Prop :=
  (∀ σ : Equiv.Perm (Fin d), ν.map (fun c e => c (permuteEdge σ e)) = ν) ∧
    ∀ k : Fin d, ν.map (fun c e => c (reflectEdge k e)) = ν

/-- The `ℓ^∞` distance between two sites. -/
def supDist (x y : Site d) : ℝ := (supNorm (x - y) : ℝ)

/-- The families `E k` of edges are far apart at range `r`: endpoints of edges in distinct families
are at `ℓ^∞` distance greater than `r`. -/
def PairwiseFar {n : ℕ} (r : ℝ) (E : Fin n → Set (Edge d)) : Prop :=
  ∀ k l, k ≠ l → ∀ e ∈ E k, ∀ e' ∈ E l, ∀ x ∈ ({e.src, e.tgt} : Set (Site d)),
    ∀ y ∈ ({e'.src, e'.tgt} : Set (Site d)), r < supDist x y

/-- A random field of edges has range of dependence `r`: its restrictions to finitely many sets of
edges whose endpoints are at pairwise `ℓ^∞` distance greater than `r` are independent. -/
def FiniteRange {Ω : Type*} [MeasurableSpace Ω] (r : ℝ) (μ : Measure Ω) (c : Ω → Edge d → ℝ) :
    Prop :=
  ∀ (n : ℕ) (E : Fin n → Set (Edge d)), PairwiseFar r E →
    iIndepFun (fun k ω (e : E k) => c ω e) μ

end

end

/-! ## The operator `L_c`, its Dirichlet Green function, the kernel form
(`LatticeHC/Model/Conductance.lean`) -/

section

open MeasureTheory
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-- `L_c u(x) = Σ_{y ∼ x} c_{xy} (u(x) - u(y))`, the operator `L_c = ∇* c ∇` (§4.1). -/
def condLaplacian (c : Edge d → ℝ) (u : Site d → ℝ) (x : Site d) : ℝ :=
  ∑ j : Fin d, (c (x, j) * (u x - u (x + unit j)) + c (x - unit j, j) * (u x - u (x - unit j)))

/-- The restriction `L_{c,U}` of `L_c` to `U × U` (§4.1). -/
def condLaplacianU (c : Edge d → ℝ) (U : Finset (Site d)) : Matrix U U ℝ :=
  fun x z => condLaplacian c (fun y => if y = z.1 then 1 else 0) x.1

/-- The Dirichlet Green function `g_U = L_{c,U}⁻¹` of `c` on `U`, extended by zero outside `U × U`
(§4.1). -/
def dirichletGreen (c : Edge d → ℝ) (U : Finset (Site d)) (x z : Site d) : ℝ :=
  if hx : x ∈ U then if hz : z ∈ U then (condLaplacianU c U)⁻¹ ⟨x, hx⟩ ⟨z, hz⟩ else 0 else 0

/-- The kernel form `𝒦(a) = Σ_{x,y} |a_x a_y| (1 + |x - y|)^{2-d}` of a function supported in `U`
(`p:Green-forms`, (H3)). -/
def kernelForm (U : Finset (Site d)) (a : Site d → ℝ) : ℝ :=
  ∑ x ∈ U, ∑ y ∈ U, |a x * a y| * (1 + euclidNorm (x - y)) ^ (2 - (d : ℝ))

end

end

/-! ## The hypotheses (H1)–(H3) (`LatticeHC/Model/Hypotheses.lean`) -/

section

open MeasureTheory

noncomputable section

variable {d : ℕ}

/-- The moment exponent `P = 64(d+1)` of (H1). -/
def momentExp (d : ℕ) : ℝ := 64 * ((d : ℝ) + 1)

/-- The exponent `P_γ = max{64, ⌈2d/γ⌉}` of (H2). -/
def ratioExp (d : ℕ) (γ : ℝ) : ℝ := max 64 (⌈2 * (d : ℝ) / γ⌉ : ℝ)

/-- (H1). The law of every `c_R` is invariant under the translations. The laws of `c`
and of every `c_R` are invariant under the coordinate permutations and reflections. For every
edge `e`, every `x` and every `R ≥ 2`,
`E[c_e^P + c_e^{-P} + c_R(e)^P + c_R(e)^{-P} + m_x^P] ≤ M^P`. -/
def HypH1 {Ω : Type*} [MeasurableSpace Ω] (d : ℕ) (M : ℝ) (μ : Measure Ω)
    (c : Ω → Edge d → ℝ) (m : Ω → Site d → ℝ) (cR : ℕ → Ω → Edge d → ℝ) : Prop :=
  (∀ R : ℕ, 2 ≤ R → IsEdgeShiftStationary (μ.map (cR R))) ∧ IsPointSymmetric (μ.map c) ∧
    (∀ R : ℕ, 2 ≤ R → IsPointSymmetric (μ.map (cR R))) ∧
    ∀ (e : Edge d) (x : Site d) (R : ℕ), 2 ≤ R →
      ∫⁻ ω, ENNReal.ofReal (c ω e) ^ momentExp d + ENNReal.ofReal (c ω e) ^ (-momentExp d) +
          ENNReal.ofReal (cR R ω e) ^ momentExp d +
          ENNReal.ofReal (cR R ω e) ^ (-momentExp d) + ENNReal.ofReal (m ω x) ^ momentExp d ∂μ ≤
        ENNReal.ofReal M ^ momentExp d

/-- (H2). For every `R ≥ 2`, the restrictions of `c_R` to finitely many sets of edges
whose endpoints are at pairwise `ℓ^∞` distance greater than `MR` are independent. For every edge
`e`, `‖c_e/c_R(e) - 1‖_{P_γ} + ‖c_R(e)/c_e - 1‖_{P_γ} ≤ M R^{-γ}`. -/
def HypH2 {Ω : Type*} [MeasurableSpace Ω] (d : ℕ) (γ M : ℝ) (μ : Measure Ω)
    (c : Ω → Edge d → ℝ) (cR : ℕ → Ω → Edge d → ℝ) : Prop :=
  ∀ R : ℕ, 2 ≤ R → FiniteRange (M * R) μ (cR R) ∧ ∀ e : Edge d,
    eLpNorm (fun ω => c ω e / cR R ω e - 1) (ENNReal.ofReal (ratioExp d γ)) μ +
        eLpNorm (fun ω => cR R ω e / c ω e - 1) (ENNReal.ofReal (ratioExp d γ)) μ ≤
      ENNReal.ofReal (M * (R : ℝ) ^ (-γ))

/-- (H3). For every `x`, `E m_x = 1`. For every finite `U` and every deterministic `a`
supported in `U`, `‖(ma)ᵀ g_U (ma)‖_2 ≤ M 𝒦(a)` and `‖Σ_x a_x (m_x - 1)‖_4 ≤ M 𝒦(a)^{1/2}`. -/
def HypH3 {Ω : Type*} [MeasurableSpace Ω] (d : ℕ) (M : ℝ) (μ : Measure Ω)
    (c : Ω → Edge d → ℝ) (m : Ω → Site d → ℝ) : Prop :=
  (∀ x : Site d, ∫ ω, m ω x ∂μ = 1) ∧
    ∀ (U : Finset (Site d)) (a : Site d → ℝ), (∀ x, x ∉ U → a x = 0) →
      eLpNorm (fun ω => ∑ x ∈ U, ∑ z ∈ U,
          m ω x * a x * dirichletGreen (c ω) U x z * (m ω z * a z)) 2 μ ≤
        ENNReal.ofReal (M * kernelForm U a) ∧
      eLpNorm (fun ω => ∑ x ∈ U, a x * (m ω x - 1)) 4 μ ≤
        ENNReal.ofReal (M * Real.sqrt (kernelForm U a))

end

end

/-! ## The continuum objects (`LatticeHC/Model/Continuum.lean`) -/

section

open MeasureTheory
open scoped ENNReal NNReal

noncomputable section

variable {d : ℕ}

/-- The continuum `ℝ^d`. -/
abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The unit cube `Q = (0, 1)^d` (§1.1). -/
def unitCube (d : ℕ) : Set (Euc d) := {z | ∀ i, 0 < z i ∧ z i < 1}

/-- The norm `‖f‖_{C³} = max_{k ≤ 3} sup_z ‖D^k f(z)‖` (Theorem B). -/
def c3Norm (f : Euc d → ℝ) : ℝ := ⨆ k : Fin 4, ⨆ z, ‖iteratedFDeriv ℝ k f z‖

/-- The Dirichlet eigenfunction `φ_k(z) = Π_i √2 sin(π (k_i + 1) z_i)` of the cube, indexed by
`k ∈ ℕ^d` (so that `k_i + 1 ≥ 1`). -/
def sineMode (k : Fin d → ℕ) (z : Euc d) : ℝ :=
  ∏ i, Real.sqrt 2 * Real.sin (Real.pi * ((k i : ℝ) + 1) * z i)

/-- The eigenvalue `π² |k + 1|²` of `−Δ_Q` for the mode `φ_k`. -/
def dirichletEigenvalue (k : Fin d → ℕ) : ℝ := Real.pi ^ 2 * ∑ i, ((k i : ℝ) + 1) ^ 2

/-- The sine coefficient `⟨f, φ_k⟩ = ∫_Q f φ_k`. -/
def sineCoeff (f : Euc d → ℝ) (k : Fin d → ℕ) : ℝ := ∫ z in unitCube d, f z * sineMode k z

/-- `(−DΔ_Q)⁻¹ f (z) = Σ_k (D π²|k|²)⁻¹ ⟨f, φ_k⟩ φ_k(z)`, the solution of `−DΔu = f` in `Q` with
zero boundary values (Theorem A.1). -/
def dirichletInverse (D : ℝ) (f : Euc d → ℝ) (z : Euc d) : ℝ :=
  ∑' k : Fin d → ℕ, (D * dirichletEigenvalue k)⁻¹ * sineCoeff f k * sineMode k z

/-- The quadratic form `∫_Q f (−DΔ_Q)⁻¹ f = Σ_k (D π²|k|²)⁻¹ ⟨f, φ_k⟩²` (Theorems B (ii) and A.1).
-/
def dirichletForm (D : ℝ) (f : Euc d → ℝ) : ℝ :=
  (∑' k : Fin d → ℕ, ENNReal.ofReal ((D * dirichletEigenvalue k)⁻¹ * sineCoeff f k ^ 2)).toReal

end

end

/-! ## The effective conductivity (`LatticeHC/Model/Corrector.lean`) -/

section

open MeasureTheory

noncomputable section

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- A measure-preserving action `(τ_x)_{x ∈ ℤ^d}` of `ℤ^d` on `(Ω, μ)` (Appendix A). -/
structure LatticeAction (d : ℕ) (μ : Measure Ω) where
  /-- The map `τ_x`. -/
  act : Site d → Ω → Ω
  act_zero : ∀ ω, act 0 ω = ω
  act_add : ∀ x y ω, act (x + y) ω = act x (act y ω)
  measurable_act : ∀ x, Measurable (act x)
  map_act : ∀ x, μ.map (act x) = μ

/-- Random conductances are stationary: `c_{x+e} = c_e ∘ τ_x` for every `x` and every edge `e`, as
random variables (Appendix A). -/
def IsStationary {μ : Measure Ω} (τ : LatticeAction d μ) (c : Ω → Edge d → ℝ) : Prop :=
  ∀ (x : Site d) (e : Edge d), (fun ω => c ω (x + e.1, e.2)) =ᵐ[μ] fun ω => c (τ.act x ω) e

/-- The embedding `F ↦ (√c_{0,e_j} F_j)_j` of a random vector into `L²(Ω; ℝ^d)`. -/
def sqrtWeighted (c : Ω → Edge d → ℝ) (F : Ω → Fin d → ℝ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j => Real.sqrt (c ω (0, j)) * F ω j

/-- The gradient `∇_j φ = φ ∘ τ_{e_j} - φ` of a function on `Ω`. -/
def stationaryGrad {μ : Measure Ω} (τ : LatticeAction d μ) (φ : Ω → ℝ) (ω : Ω) : Fin d → ℝ :=
  fun j => φ (τ.act (unit j) ω) - φ ω

/-- The square of a square root is bounded by the absolute value of the radicand. -/
lemma sq_sqrt_le_abs (x : ℝ) : (Real.sqrt x) ^ 2 ≤ |x| := by
  rcases le_or_gt 0 x with hx | hx
  · rw [Real.sq_sqrt hx]
    exact le_abs_self x
  · rw [Real.sqrt_eq_zero_of_nonpos (le_of_lt hx)]
    simp

/-- The weighted embedding `ω ↦ (√(c ω (0,j)) F ω j)_j` is measurable. -/
lemma measurable_sqrtWeighted (c : Ω → Edge d → ℝ) (F : Ω → Fin d → ℝ)
    (hcm : ∀ e, Measurable fun ω => c ω e) (hF : Measurable F) :
    Measurable (sqrtWeighted c F) := by
  have hcoord : Measurable (fun ω : Ω => fun j : Fin d =>
      Real.sqrt (c ω (0, j)) * F ω j) :=
    measurable_pi_lambda _ fun j =>
      (Real.continuous_sqrt.measurable.comp (hcm (0, j))).mul
        ((measurable_pi_apply j).comp hF)
  exact (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).measurable.comp hcoord

omit [MeasurableSpace Ω] in
/-- The squared norm of the weighted embedding is bounded coordinatewise. -/
lemma norm_sq_sqrtWeighted_le (c : Ω → Edge d → ℝ) (F : Ω → Fin d → ℝ)
    (ω : Ω) :
    ‖sqrtWeighted c F ω‖ ^ 2 ≤ ∑ j, |c ω (0, j)| * (F ω j) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [sqrtWeighted, WithLp.ofLp_toLp, mul_pow]
  exact mul_le_mul_of_nonneg_right (sq_sqrt_le_abs _) (sq_nonneg _)

/-- The coordinatewise weighted square bound is integrable. -/
lemma integrable_abs_mul_sum {μ : Measure Ω} {c : Ω → Edge d → ℝ}
    (hc : ∀ j, Integrable (fun ω => c ω (0, j)) μ) (a : Fin d → ℝ) :
    Integrable (fun ω => ∑ j, |c ω (0, j)| * a j) μ := by
  refine integrable_finsetSum Finset.univ fun j _ => ?_
  exact ((hc j).abs).mul_const (a j)

/-- The squared norm of the weighted gradient is bounded by the conductance bound. -/
lemma norm_sq_sqrtWeighted_grad_le {μ : Measure Ω} (τ : LatticeAction d μ)
    {c : Ω → Edge d → ℝ} {φ : Ω → ℝ} {C : ℝ} (hC : ∀ ω, |φ ω| ≤ C) (ω : Ω) :
    ‖sqrtWeighted c (stationaryGrad τ φ) ω‖ ^ 2 ≤
      ∑ j, |c ω (0, j)| * (2 * |C|) ^ 2 := by
  refine (norm_sq_sqrtWeighted_le c (stationaryGrad τ φ) ω).trans ?_
  refine Finset.sum_le_sum fun j _ => ?_
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have h1 : |φ (τ.act (unit j) ω)| ≤ C := hC _
  have h2 : |φ ω| ≤ C := hC _
  have h3 : |stationaryGrad τ φ ω j| ≤ 2 * |C| := by
    calc |stationaryGrad τ φ ω j| = |φ (τ.act (unit j) ω) - φ ω| := rfl
      _ ≤ |φ (τ.act (unit j) ω)| + |φ ω| := abs_sub _ _
      _ ≤ C + C := add_le_add h1 h2
      _ ≤ |C| + |C| := add_le_add (le_abs_self C) (le_abs_self C)
      _ = 2 * |C| := by ring
  calc (stationaryGrad τ φ ω j) ^ 2 = |stationaryGrad τ φ ω j| ^ 2 := (sq_abs _).symm
    _ ≤ (2 * |C|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h3 2

/-- A constant vector `p` belongs to `𝓗_c` when `E c_{0,e_j} < ∞`. -/
theorem memLp_sqrtWeighted_const {μ : Measure Ω} {c : Ω → Edge d → ℝ}
    (hcm : ∀ e, Measurable fun ω => c ω e) (hc : ∀ j, Integrable (fun ω => c ω (0, j)) μ)
    (p : Fin d → ℝ) : MemLp (sqrtWeighted c fun _ => p) 2 μ := by
  have hmeas : Measurable (sqrtWeighted c fun _ => p) :=
    measurable_sqrtWeighted c _ hcm measurable_const
  rw [memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable]
  refine Integrable.mono' (integrable_abs_mul_sum hc fun j => (p j) ^ 2)
    ((hmeas.norm.pow_const 2).aestronglyMeasurable) ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact norm_sq_sqrtWeighted_le c (fun _ => p) ω

/-- The gradient of a bounded measurable function belongs to `𝓗_c` when `E c_{0,e_j} < ∞`. -/
theorem memLp_sqrtWeighted_grad {μ : Measure Ω} (τ : LatticeAction d μ)
    {c : Ω → Edge d → ℝ}
    (hcm : ∀ e, Measurable fun ω => c ω e) (hc : ∀ j, Integrable (fun ω => c ω (0, j)) μ)
    {φ : Ω → ℝ} (hφ : Measurable φ) (hb : ∃ C, ∀ ω, |φ ω| ≤ C) :
    MemLp (sqrtWeighted c (stationaryGrad τ φ)) 2 μ := by
  obtain ⟨C, hC⟩ := hb
  have hFmeas : Measurable (stationaryGrad τ φ) := by
    apply measurable_pi_lambda
    intro j
    exact (hφ.comp (τ.measurable_act (unit j))).sub hφ
  have hmeas : Measurable (sqrtWeighted c (stationaryGrad τ φ)) :=
    measurable_sqrtWeighted c _ hcm hFmeas
  rw [memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable]
  refine Integrable.mono' (integrable_abs_mul_sum hc fun _ => (2 * |C|) ^ 2)
    ((hmeas.norm.pow_const 2).aestronglyMeasurable) ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact norm_sq_sqrtWeighted_grad_le τ hC ω

variable {μ : Measure Ω}

/-- The image of `𝒢` in `L²(Ω; ℝ^d)`: the closure of the span of the gradients of bounded measurable
functions (Appendix A). -/
def gradientSubspace (τ : LatticeAction d μ) (c : Ω → Edge d → ℝ)
    (hcm : ∀ e, Measurable fun ω => c ω e) (hc : ∀ j, Integrable (fun ω => c ω (0, j)) μ) :
    Submodule ℝ (Lp (EuclideanSpace ℝ (Fin d)) 2 μ) :=
  (Submodule.span ℝ {G | ∃ (φ : Ω → ℝ) (hφ : Measurable φ) (hb : ∃ C, ∀ ω, |φ ω| ≤ C),
    G = (memLp_sqrtWeighted_grad τ hcm hc hφ hb).toLp _}).topologicalClosure

instance (τ : LatticeAction d μ) (c : Ω → Edge d → ℝ) (hcm : ∀ e, Measurable fun ω => c ω e)
    (hc : ∀ j, Integrable (fun ω => c ω (0, j)) μ) :
    (gradientSubspace τ c hcm hc).HasOrthogonalProjection := by
  haveI : CompleteSpace (gradientSubspace τ c hcm hc) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  exact Submodule.HasOrthogonalProjection.ofCompleteSpace _

/-- The image of `F_p = (Id - Π) p` in `L²(Ω; ℝ^d)` (`(e:corrector)`). -/
def correctedField (τ : LatticeAction d μ) (c : Ω → Edge d → ℝ)
    (hcm : ∀ e, Measurable fun ω => c ω e) (hc : ∀ j, Integrable (fun ω => c ω (0, j)) μ)
    (p : Fin d → ℝ) : Lp (EuclideanSpace ℝ (Fin d)) 2 μ :=
  (memLp_sqrtWeighted_const hcm hc p).toLp _ -
    (gradientSubspace τ c hcm hc).starProjection ((memLp_sqrtWeighted_const hcm hc p).toLp _)

/-- The effective conductivity `A_*` of stationary conductances `c`, `p · A_* q = ⟨F_p, F_q⟩_c`
(`(e:corrector)`), for `E c_{0,e_j} < ∞`. -/
def effConductivity (τ : LatticeAction d μ) (c : Ω → Edge d → ℝ)
    (hcm : ∀ e, Measurable fun ω => c ω e) (hc : ∀ j, Integrable (fun ω => c ω (0, j)) μ) :
    Matrix (Fin d) (Fin d) ℝ :=
  fun i j => inner ℝ (correctedField τ c hcm hc (Pi.single i 1))
    (correctedField τ c hcm hc (Pi.single j 1))

end

end

/-! ## Test functions (`LatticeProb/Analysis/Sobolev/Defs.lean`) -/

namespace Sobolev

/-- `ℝ^d` as a Euclidean space. -/
abbrev Space (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- `φ ∈ C_c^∞(D)`. -/
def IsTestFn {d : ℕ} (D : Set (Space d)) (φ : Space d → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ D

end Sobolev

/-! ## The cited interior Schauder estimate (`LatticeHC/External/SchauderInterior.lean`) -/

/-- The interior Schauder estimate for Poisson's equation at unit scale (GT01, Theorem 4.6). -/
def SchauderInterior (d : ℕ) : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 → ∃ C : ℝ, ∀ (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (K₀ K₁ : ℝ), ContDiff ℝ 2 u →
    (∀ x ∈ Metric.closedBall x₀ 2, |u x| ≤ K₀) →
    (∀ x ∈ Metric.closedBall x₀ 2, ∀ y ∈ Metric.closedBall x₀ 2,
      |∑ i, iteratedFDeriv ℝ 2 u x ![EuclideanSpace.single i 1, EuclideanSpace.single i 1]| ≤
          K₁ ∧
        |∑ i, iteratedFDeriv ℝ 2 u x ![EuclideanSpace.single i 1, EuclideanSpace.single i 1] -
            ∑ i, iteratedFDeriv ℝ 2 u y ![EuclideanSpace.single i 1, EuclideanSpace.single i 1]| ≤
          K₁ * dist x y ^ α) →
    ∀ x ∈ Metric.closedBall x₀ 1, ‖iteratedFDeriv ℝ 2 u x‖ ≤ C * (K₀ + K₁)
-- VOCABULARY-END

/-! ## The theorem -/

open MeasureTheory in
/-- **General homogenization** (Theorem A.1, `t:general`): for `d ≥ 3` and
`γ > 0`, under the interior Schauder estimate `hSch`, there is `θ ∈ (0, 1/2]` such that for every
`M ≥ 2` there is `C` such that, for every probability space with a measure-preserving action of
`ℤ^d` and all stationary positive conductances `c`, positive weights `m` and positive
approximations `c_R` satisfying (H1)–(H3), the effective conductivity is `A_* = D Id` with
`D ∈ [M⁻¹, M]`, and for every `L ≥ 2`, every test function `f ∈ C_c^∞(Q)` and every `u_L`
vanishing off `U_L` with `L² L_c u_L = m f_L` in `U_L`,
`(E L^{-d} Σ_{x∈U_L} m_x |u_L(x) − u(x/L)|²)^{1/2} ≤ C ‖f‖_{C³} L^{-θ/3}` and
`E |L^{-(d+2)} (m f_L)ᵀ g_{U_L} (m f_L) − ∫_Q f (−DΔ_Q)⁻¹ f| ≤ C ‖f‖²_{C³} L^{-θ}`,
where `u = (−DΔ_Q)⁻¹ f`. -/
theorem general_homogenization {d : ℕ} (hd : 3 ≤ d)
    (hSch : SchauderInterior d) (γ : ℝ) (hγ : 0 < γ) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 2 ∧ ∀ M : ℝ, 2 ≤ M → ∃ C : ℝ,
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (τ : LatticeAction d μ) (c : Ω → Edge d → ℝ) (m : Ω → Site d → ℝ)
        (cR : ℕ → Ω → Edge d → ℝ) (hcm : ∀ e, Measurable fun ω => c ω e),
        (∀ x, Measurable fun ω => m ω x) → (∀ R e, Measurable fun ω => cR R ω e) →
        IsStationary τ c → (∀ ω e, 0 < c ω e) → (∀ ω x, 0 < m ω x) →
        (∀ R ω e, 0 < cR R ω e) →
        HypH1 d M μ c m cR → HypH2 d γ M μ c cR → HypH3 d M μ c m →
      ∃ D : ℝ, D ∈ Set.Icc M⁻¹ M ∧
        (∃ hint : ∀ j, Integrable (fun ω => c ω (0, j)) μ,
          effConductivity τ c hcm hint = D • (1 : Matrix (Fin d) (Fin d) ℝ)) ∧
        ∀ L : ℕ, 2 ≤ L → ∀ f : Euc d → ℝ, Sobolev.IsTestFn (unitCube d) f →
        ∀ uL : Ω → Site d → ℝ, (∀ ω x, x ∉ openBox d L → uL ω x = 0) →
          (∀ ω, ∀ x ∈ openBox d L, (L : ℝ) ^ 2 * condLaplacian (c ω) (uL ω) x =
              m ω x * f ((L : ℝ)⁻¹ • toEuc x)) →
          (∫⁻ ω, ENNReal.ofReal ((L : ℝ) ^ (-(d : ℝ)) * ∑ x ∈ openBox d L,
              m ω x * (uL ω x - dirichletInverse D f ((L : ℝ)⁻¹ • toEuc x)) ^ 2) ∂μ)
                ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (C * c3Norm f * (L : ℝ) ^ (-(θ / 3))) ∧
          ∫⁻ ω, ‖(L : ℝ) ^ (-((d : ℝ) + 2)) * ∑ x ∈ openBox d L, ∑ z ∈ openBox d L,
                m ω x * f ((L : ℝ)⁻¹ • toEuc x) * dirichletGreen (c ω) (openBox d L) x z *
                  (m ω z * f ((L : ℝ)⁻¹ • toEuc z)) - dirichletForm D f‖ₑ ∂μ ≤
            ENNReal.ofReal (C * c3Norm f ^ 2 * (L : ℝ) ^ (-θ)) := by
  sorry

end GeneralHomogenization
end StatementAudit
end LatticeHC
