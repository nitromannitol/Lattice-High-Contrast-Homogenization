# Correspondence between the paper and the formalization

Appendix A of [the paper](paper/vrjp.pdf) is the specification of this library. Each of its five results has one Lean theorem, in its own file under [`LatticeHC/Frozen/`](LatticeHC/Frozen/). The statement lies between the comment lines `FROZEN-STATEMENT-BEGIN` and `FROZEN-STATEMENT-END`, and the header of the file quotes the paper and lists how the statement reads it. The definitions that the statements share are in [`LatticeHC/Model/`](LatticeHC/Model/). The paper is cited by its labels.

## The statements

| Paper | Label | Lean theorem | Hypotheses beyond the paper's |
|---|---|---|---|
| Theorem A.1 | `t:general` | `LatticeHC.Frozen.general_homogenization` | `hSch`, the interior Schauder estimate |
| Proposition A.2 | `p:finite-range` | `LatticeHC.Frozen.finite_range_rate` | none |
| Proposition A.3 | `p:coarse` | `LatticeHC.Frozen.coarse_grained_rate` | none |
| Lemma A.4 | `l:diffusivity` | `LatticeHC.Frozen.effective_conductivity` | none |
| Step 3 of the proof of Proposition A.2 | `e:weak-input-hc`, `e:weak-input` | `LatticeHC.Frozen.weak_norm_input` | none |
| Theorem A.1 | `t:general` | `LatticeHC.general_homogenization_unconditional` | none |
| Gilbarg and Trudinger, Theorem 4.6, cited in Step 2 of the proof of Theorem A.1 | | `LatticeHC.schauderInterior` | none |

The theorem `LatticeHC.general_homogenization_unconditional`, in [`LatticeHC/Support/GeneralUnconditional.lean`](LatticeHC/Support/GeneralUnconditional.lean), has the statement of `LatticeHC.Frozen.general_homogenization` with the hypothesis `hSch` deleted; an `example` in the same file derives the type of the second from the first. The theorem `LatticeHC.schauderInterior` is in [`LatticeHC/Support/Schauder/Interior.lean`](LatticeHC/Support/Schauder/Interior.lean). The section on the Schauder estimate below describes both.

Proposition A.2 and Proposition A.3 use `weak_norm_input` as a proved theorem inside their proofs, not as a hypothesis. Lemma A.4 takes the conclusion of Proposition A.3 as a hypothesis, `hrate`, which Proposition A.3 supplies. Theorem A.1 applies Proposition A.3 and Lemma A.4 inside its proof. None of the four statements other than Theorem A.1 uses `hSch`.

## Conventions of the transcription

**Lattice.** Sites are `LatticeProb.Site d`, that is `Fin d → ℤ`. The edge `{x, x + e_j}` is `(x, j) : Edge d`, oriented from `x` to `x + e_j`, and `∇u(e) = u(x + e_j) − u(x)`. A field of conductances is a function `Edge d → ℝ`. The open box `U_L = (0,L)^d ∩ ℤ^d` is `openBox d L`, the lattice cube `z + {0,…,L}^d` is `latticeCube z L`, and `□_n = {0,…,3^n}^d` is `triadicCube d n`. The embedding of `ℤ^d` in `ℝ^d` is `toEuc`.

**Operators.** `L_c u(x) = Σ_{y∼x} c_{xy}(u(x) − u(y))` is `condLaplacian c u x`. The Dirichlet Green function `g_U = L_{c,U}⁻¹`, extended by zero outside `U × U`, is `dirichletGreen c U`. The kernel form `𝒦(a)` of (H3) is `kernelForm U a`, the sum over the finite set `U` that contains the support of `a`.

**Coarse-grained matrices.** `A_□` and `B_□` of (e:AB) are `coarseA c z L hc` and `coarseB c z L hc`. They are defined as the unique matrices with the properties of (e:AB), whose existence and uniqueness are proved theorems; the positivity of `c` on the edges of `□` is an argument. The face weights, the energy `ℰ_□` and the mean gradient `𝒢_□` are `faceWeight`, `cubeEnergy` and `cubeMeanGrad`.

**Probability.** A probability space is `(Ω, μ)` with `[IsProbabilityMeasure μ]`, in every universe. The measure-preserving action `(τ_x)` is `LatticeAction d μ`, and stationarity `c_{x+e} = c_e ∘ τ_x` is an almost sure equality (`IsStationary`). Laws are pushforwards `μ.map`. The fields are assumed measurable. Moments are lower integrals of powers in `ℝ≥0∞`, so `0^{−P} = ∞`, and `‖·‖_p` is `eLpNorm`. Expectations of nonnegative quantities in a conclusion are lower integrals. The condition `E m_x = 1` is a Bochner integral, which forces integrability.

**Effective conductivity.** `A_*` of (e:corrector) is `effConductivity τ c hcm hint`, built in `L²(Ω; ℝ^d)` through `F ↦ (√c_{0,e_j} F_j)_j`. It takes the measurability of `c` and `E c_{0,e_j} < ∞` as arguments, so a statement that asserts `A_* = D Id` also asserts this integrability.

**Continuum.** `Q = (0,1)^d` is `unitCube d`, and `f ∈ C_c^∞(Q)` is `Sobolev.IsTestFn (unitCube d) f`. `‖f‖_{C³}` is `c3Norm f`, the maximum over the orders `k ≤ 3` of `sup ‖D^k f‖`. `(−DΔ_Q)⁻¹ f` is `dirichletInverse D f`, defined by the sine series, and `∫_Q f(−DΔ_Q)⁻¹f` is `dirichletForm D f`.

**Matrices.** `‖·‖` on matrices is the `ℓ²` operator norm (`Matrix.Norms.L2Operator`), and `A ⪯ B` is `(B − A).PosSemidef`.

## How the statements read the paper

- **Order of the constants.** In Theorem A.1, `θ` is chosen after `γ` and before `M`, and `C` after `M` and before the probability space, so both are uniform over the laws, as `θ(d,γ)` and `C(d,γ,M)` say. `D` is chosen after the law, since it is `A_*` of that law. In Proposition A.3, `κ_*` comes before `M`, `C` before the law and `D` after it. In Proposition A.2, `κ_d` and `C(d)` come before `M`, `C(d,M)` before `R` and the law, and the means `a_n`, `b_n` after the law.
- **Standing assumptions.** The assumptions stated before (H1) are hypotheses of the theorems: `c` is stationary for a measure-preserving action, and `c`, `m` and every `c_R` are measurable and positive at every point. Pointwise positivity and an exact action are slightly stronger than their almost sure versions; a field that is positive only almost surely can be modified on a null set. (H1) to (H3) are the displays of the paper, as `HypH1`, `HypH2` and `HypH3`.
- **The family `c_R`.** The paper defines `c_R` for integers `R ≥ 2`. The Lean family is indexed by every natural number, so positivity and measurability are also required at `R = 0` and `R = 1`. Since (H1) and (H2) only concern `R ≥ 2`, setting `c_0 = c_1 = c_2` meets these requirements.
- **The solution `u_L`.** Theorem A.1 quantifies over every `u_L` that vanishes outside `U_L` and solves the equation. For positive conductances it exists and is unique, and it is a measurable function of the environment (`measurable_dirichlet_solution`), so the lower integrals in the two conclusions are expectations.
- **Lemma A.4.** "`D` as in Proposition `p:coarse`" is read as every `D ∈ [M⁻¹, M]` that satisfies (e:coarse-main) for some `κ > 0` and `C`. Such a `D` is unique.
- **Proposition A.2.** `r_R` is the natural number `⌈log₃(C(d)(R+1))⌉`. The means are entrywise Bochner integrals. The off-diagonal entries are integrable under the hypotheses (`integrable_coarse_entry_of_isFiniteRangeLaw`), so the identities `E A_{ij} = 0` are not the default value of a non-integrable function.
- **The weak-norm estimate.** The choices of Step 2 (`ε ≤ ε₀`, `n₀ ≥ r_R` with `δ_{n₀} ≤ ε/M`, and the conductances divided by `(a_{n₀}/b_{n₀})^{1/2}`, with their own means) are quantified universally, as the condition "if `ε ≤ ε₀` in Step 2" requires. Both displays are stated in `[0, ∞]`, with `v_k` the definition `coarseDeviation`; the decrease `δ_k − δ_n` is nonnegative because `δ` is nonincreasing. The constant `C(d)` of `r_R` is asserted to exist, as in the paper; the proof gives `κ₀ = 1/4` and `C(d) = 1`.
- **Universes.** The statements hold for a probability space in every universe; the proof reduces to `Type` ([`Support/AppendixA/UniverseReduction.lean`](LatticeHC/Support/AppendixA/UniverseReduction.lean)).

## The interior Schauder estimate

The paper bounds the derivatives up to order four of the continuum solution `u = (−DΔ_Q)⁻¹ f` with the interior Schauder estimate, citing Section 4.3 of Gilbarg and Trudinger, which contains Theorem 4.6. The proposition `LatticeHC.External.SchauderInterior d` says: for every `α ∈ (0,1)` there is `C` such that, for every `C²` function `u` on `ℝ^d`, every center `x₀` and all `K₀`, `K₁`, if `|u| ≤ K₀`, `|Δu| ≤ K₁` and `|Δu(x) − Δu(y)| ≤ K₁ |x − y|^α` on the closed ball of radius 2, then `‖D²u‖ ≤ C (K₀ + K₁)` on the closed ball of radius 1. The Laplacian is written as `Σ_i ∂_i² u`. This is weaker than Theorem 4.6 at `R = 1`: `u` is `C²` on all of `ℝ^d`, and only the supremum of the second derivatives is concluded.

The proof of Theorem A.1 uses the estimate in two places, `exists_norm_iteratedFDeriv_two_dirichletInverse_le` ([`Support/TwoScale/ContinuumC2.lean`](LatticeHC/Support/TwoScale/ContinuumC2.lean)) and `exists_abs_fourth_deriv_dirichletInverse_le` ([`Support/TwoScale/ContinuumC4.lean`](LatticeHC/Support/TwoScale/ContinuumC4.lean)). The two bounds they give are collected in the proposition `DirichletInverseBounds d` ([`Support/TwoScale/DirichletInverseBounds.lean`](LatticeHC/Support/TwoScale/DirichletInverseBounds.lean)). The repository removes the hypothesis in two ways.

- `LatticeHC.schauderInterior` proves `SchauderInterior d` for every `d`. It cuts `u` off near the point, follows the heat average of a second derivative of `u` in time, and bounds the time derivative of that average by `C (K₀ + K₁) t^{α/2−1}`, which is integrable at `0`: the part near the point through the Hölder bound on `Δu`, the part far from it through the Gaussian tail of the derivatives of the heat kernel.
- `LatticeHC.general_homogenization_unconditional` does not use the Schauder estimate. The continuum solution and its pure second derivatives have one derivative to spare, so a global bound suffices: `exists_norm_iteratedFDeriv_two_le_of_bounded` ([`Support/Heat/HessianBound.lean`](LatticeHC/Support/Heat/HessianBound.lean)) gives `‖D²v‖ ≤ C(d) (A + B)` on `ℝ^d` for every `C⁴` function `v` with bounded derivatives, `|v| ≤ A` and `‖∇Δv‖ ≤ B`, by a Duhamel argument for the heat kernel. This proves `DirichletInverseBounds d` ([`Support/TwoScale/ContinuumC2Free.lean`](LatticeHC/Support/TwoScale/ContinuumC2Free.lean), [`Support/TwoScale/ContinuumC4Free.lean`](LatticeHC/Support/TwoScale/ContinuumC4Free.lean)), and `general_homogenization_provider_of` ([`Support/GeneralProviderOf.lean`](LatticeHC/Support/GeneralProviderOf.lean)) proves Theorem A.1 from it.

## The other displays of Appendix A

Appendix A has four theorem-like statements, Theorem A.1 to Lemma A.4, and its other labels are displays. Each is a definition in [`LatticeHC/Model/`](LatticeHC/Model/), a part of one of the five statements, or a lemma used by the proofs. A lemma is stated in the form its proof needs, which can differ from the printed display. Paths are relative to [`LatticeHC/`](LatticeHC/).

| Label | Lean |
|---|---|
| `e:corrector` | The definition `effConductivity` (`Model/Corrector.lean`), used in the statements of Lemma A.4 and Theorem A.1 |
| `e:energy`, `e:AB` | The definitions `faceWeight`, `cubeEnergy`, `cubeMeanGrad`, `coarseA`, `coarseB` (`Model/Coarse.lean`) |
| `e:Neumann-Euler` | `exists_neumann_maximizer` (`Support/AppendixA/NeumannOptimizer.lean`) |
| `e:J-response` | `cubeEnergy_neumann_sub_dirichlet` (`Support/AppendixA/JResponse.lean`); the duality is `two_mul_dotProduct_le_coarse` (`Support/AppendixA/CoarseDuality.lean`) |
| `e:coefficient-upper` | `dotProduct_coarseA_le`, `dotProduct_coarseB_le` (`Support/AppendixA/CoefficientUpper.lean`, `CoefficientUpperB.lean`) |
| `e:matrix-sandwich` | The upper bound is `dotProduct_coarseA_le_avg`, `dotProduct_coarseB_le_avg` (`Support/AppendixA/Sandwich.lean`). No declaration states the lower bound in the printed form; its content enters through `opNorm_sub_le_of_sandwich` (`Support/AppendixA/CoarseSandwichNorm.lean`) |
| `e:FR-moments` | A part of the hypothesis `IsFiniteRangeLaw` (`Model/Hypotheses.lean`) |
| `e:FR-conc` | `exists_child_average_moment_le` (`Support/WeakNorm/MzChild.lean`); the `L²` form is in `Support/AppendixA/BlockAverageVariance.lean` |
| `e:FR-var` | `Support/AppendixA/VarianceGap.lean` |
| `e:FR-normalized` | `Support/WeakNorm/Normalize.lean` |
| `e:FR-max` | No single declaration states the printed display; the estimates it serves are in `Support/WeakNorm/Maximal.lean`, `DeviationAbove.lean` and `DeviationAbovePoly.lean` |
| `e:FR-fluct` | `Support/AppendixA/VarianceFluct.lean` |
| `e:coarse-main` | The conclusion of Proposition A.3 and the hypothesis `hrate` of Lemma A.4 |
| `e:general-dirichlet`, `e:general-bracket` | The two bounds of Theorem A.1, proved by `exists_dirichlet_rate` and `exists_bracket_rate` (`Support/TwoScale/DirichletRate.lean`, `BracketRate.lean`) |
| `e:primal-dual` | `Support/TwoScale/PrimalDual.lean` and `BracketGap.lean` |
| `e:local-corrector` | `Support/Analysis/LocalCorrector.lean` |

Two displays that Appendix A uses are in an earlier section of the paper. The weighted Sobolev inequality `e:weighted-Sobolev`, which the paper cites from Andres, Deuschel and Slowik, is proved in `Support/Analysis/WeightedSobolev.lean`. The bound on the lattice Green kernel `e:reference-kernel` comes from `exists_srwGreenInf_gradient` of the [Lattice-Probability](https://github.com/nitromannitol/Lattice-Probability) library, used in `Support/TwoScale/GreenGradSum.lean`.

## Where the proofs depart from the paper

The statements follow the paper; the proofs take a different route in these places.

- **The weak-norm estimate.** The paper states this estimate on the lattice and transcribes it from Armstrong and Kuusi only in outline, through a weak norm on the torus. The Lean proof uses instead the multiscale Besov seminorm of Armstrong and Kuusi built from averages over triadic subcubes. The statement does not mention a norm, so it is unaffected.
- **Theorem A.1.** The tiles of the two-scale expansion may have any side `r ≥ 2` with `r` of order `L^{1/(1+κ)}`, not only a power of three, since Proposition A.3 holds for cubes of every side and corner. Step 4 applies Hölder's inequality with the exponents `(6, 6/5)` and two measurable majorants of `ℰ_L(u_L − φ)` in place of `P/(P − 2)`. The exponent is `θ = min(1/2, κ/(1+κ))`.
- **Lemma A.4.** The two energy identities are replaced by one-sided comparisons; on the Neumann side, the variational characterization of `B_□` is tested at the harmonic coordinate.
- **The continuum solution.** In `general_homogenization_unconditional`, the bounds on the derivatives of `(−DΔ_Q)⁻¹ f` come from the heat semigroup instead of the interior Schauder estimate, as described above.
