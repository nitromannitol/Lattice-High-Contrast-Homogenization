# Comparator check of Theorem A.1

This directory contains a Mathlib-only comparator challenge for Theorem A.1 (label `t:general`), the main theorem of Appendix A of *Quantitative homogenization of the vertex-reinforced walk*.

| Directory | Challenge theorem | Library theorem |
| --- | --- | --- |
| `GeneralHomogenization/` | `LatticeHC.StatementAudit.GeneralHomogenization.general_homogenization` | `LatticeHC.Frozen.general_homogenization` |

## The files

- `GeneralHomogenization/Challenge.lean` imports `Mathlib` and nothing else. It rebuilds from Mathlib every object the theorem mentions: the lattice `Site d = Fin d → ℤ` with its norms, the edges `Edge d` and the open boxes `U_L`, the lattice symmetries and the finite range of dependence, the operator `L_c` with its Dirichlet Green function `g_U` and the kernel form, the hypotheses `HypH1`, `HypH2` and `HypH3`, the measure-preserving action `LatticeAction` of `ℤ^d` with the stationarity `IsStationary` and the effective conductivity `effConductivity`, the continuum objects (the norm `c3Norm`, the inverse `dirichletInverse` and the form `dirichletForm` of the Dirichlet Laplacian on the unit cube), the test functions `Sobolev.IsTestFn`, and the interior Schauder estimate `SchauderInterior`. It states the theorem and ends with one `sorry`. A reader checks what this file says, not how it is proved.
- `GeneralHomogenization/SolutionBasic.lean` is a verbatim copy of the vocabulary block of `Challenge.lean`, between `VOCABULARY-BEGIN` and `VOCABULARY-END`. It imports only `Mathlib`, so the vocabulary elaborates in the solution exactly as in the challenge.
- `GeneralHomogenization/Solution.lean` imports the library, `SolutionBasic` and the bridge in `Support/`, restates the theorem of the challenge byte for byte, and proves it from `LatticeHC.Frozen.general_homogenization`.
- `Support/GeneralHomogenizationBridge.lean` identifies the definitions of the challenge with those of the library. The copies are definitionally equal to the originals, so these identities are `rfl`. The one exception is the action `LatticeAction`, a structure that carries the maps `τ_x`: the two copies are different types. The bridge sends an action of the challenge to one of the library field by field, applies the library theorem to it, and checks that everything that mentions the action (`IsStationary`, `stationaryGrad`, `gradientSubspace`, `correctedField`, `effConductivity`) agrees by `rfl`.
- `GeneralHomogenization/comparator.json` names the two modules and the theorem, and permits only the axioms `propext`, `Quot.sound` and `Classical.choice`. It enables the replay of the proof by the independent kernel nanoda.

[leanprover/comparator](https://github.com/leanprover/comparator) elaborates both statements, requires them to coincide, replays the proof of the solution through the Lean kernel and nanoda, and rejects any axiom outside the permitted three. Nothing that the solution imports can change the statement of the challenge.

## What the challenge states

For `d ≥ 3` and `γ > 0`, with the interior Schauder estimate `hSch` as a hypothesis, there is an exponent `θ ∈ (0, 1/2]` such that for every `M ≥ 2` there is a constant `C`, uniform over the probability spaces, with the following property. For every probability space `(Ω, μ)` with a measure-preserving action `τ` of `ℤ^d`, every stationary, measurable, positive conductance field `c`, every measurable positive weight field `m` and every family `c_R` of measurable positive conductances that satisfy (H1) to (H3):

- **Effective conductivity.** The effective conductivity of `c` is `A_* = D Id` for some `D ∈ [M⁻¹, M]`. The statement asserts the integrability `E c_{0,e_j} < ∞` under which `A_*` is defined.
- **Dirichlet problem.** For every `L ≥ 2`, every test function `f ∈ C_c^∞(Q)` and every `u_L` that vanishes off `U_L` and satisfies `L² L_c u_L = m f_L` in `U_L`, where `f_L(x) = f(x/L)`, `(E L^{-d} Σ_{x∈U_L} m_x |u_L(x) − u(x/L)|²)^{1/2} ≤ C ‖f‖_{C³} L^{-θ/3}`, with `u = (−DΔ_Q)⁻¹ f`.
- **Bracket.** For the same `L`, `f` and `u_L`, `E |L^{-(d+2)} (m f_L)ᵀ g_{U_L} (m f_L) − ∫_Q f (−DΔ_Q)⁻¹ f| ≤ C ‖f‖²_{C³} L^{-θ}`.

(H1) to (H3) are the displays of the paper. The expectations are lower integrals of nonnegative quantities, and `(−DΔ_Q)⁻¹` is defined by the sine series of the cube. The only hypothesis that is not a property of the model is `hSch`, which the library also proves (`LatticeHC.schauderInterior`); it is a hypothesis, never an axiom.

## Where the definitions come from

Every definition of the challenge is a copy of the definition of the same name in the files below. The `LatticeProb` files are in the `lattice-probability` package at the revision pinned in `lake-manifest.json`.

| Challenge declarations | Source |
| --- | --- |
| `Site`, `unit` | `LatticeProb/Site.lean` |
| `supNorm`, `euclidNorm` | `LatticeProb/Walk/Shells.lean`, `LatticeProb/Walk/Ball.lean` |
| `Sobolev.Space`, `Sobolev.IsTestFn` | `LatticeProb/Analysis/Sobolev/Defs.lean` |
| `openBox`, `Edge`, `Edge.src`, `Edge.tgt`, `toEuc` | `LatticeHC/Model/Lattice.lean` |
| `shiftEdgeField`, `IsEdgeShiftStationary`, `permuteSite`, `permuteEdge`, `reflectSite`, `reflectEdge`, `IsPointSymmetric`, `supDist`, `PairwiseFar`, `FiniteRange` | `LatticeHC/Model/Symmetry.lean` |
| `condLaplacian`, `condLaplacianU`, `dirichletGreen`, `kernelForm` | `LatticeHC/Model/Conductance.lean` |
| `momentExp`, `ratioExp`, `HypH1`, `HypH2`, `HypH3` | `LatticeHC/Model/Hypotheses.lean` |
| `Euc`, `unitCube`, `c3Norm`, `sineMode`, `dirichletEigenvalue`, `sineCoeff`, `dirichletInverse`, `dirichletForm` | `LatticeHC/Model/Continuum.lean` |
| `LatticeAction`, `IsStationary`, `sqrtWeighted`, `stationaryGrad`, `gradientSubspace`, `correctedField`, `effConductivity`, and the seven lemmas below | `LatticeHC/Model/Corrector.lean` |
| `SchauderInterior` | `LatticeHC/External/SchauderInterior.lean` |

The definition of `effConductivity` uses seven lemmas of the library, which supply proofs inside the definition: `memLp_sqrtWeighted_const`, `memLp_sqrtWeighted_grad` and the five bounds `sq_sqrt_le_abs`, `measurable_sqrtWeighted`, `norm_sq_sqrtWeighted_le`, `integrable_abs_mul_sum` and `norm_sq_sqrtWeighted_grad_le`. They are copied with their proofs, so that the vocabulary contains every constant the comparator follows; the last five are local to their file in the library and ordinary lemmas in the challenge. The library names `LatticeHC.External.SchauderInterior` and `LatticeProb.Sobolev.IsTestFn` are `SchauderInterior` and `Sobolev.IsTestFn` in the namespace of the challenge, and no other name changes. The challenge theorem is the library statement with `LatticeHC.Frozen.` dropped from its name, the qualifiers of those two names removed, and `open LatticeHC LatticeProb MeasureTheory in` written `open MeasureTheory in`.

## Running the checks

From the repository root, the challenge elaborates with Mathlib alone, and the vocabulary blocks of `Challenge.lean` and `SolutionBasic.lean` must be identical:

```bash
bash LatticeHCAudit/check_standalone.sh LatticeHCAudit/GeneralHomogenization/Challenge.lean
bash LatticeHCAudit/check_standalone.sh --vocabulary
```

The first command should end with `rc=0` and print exactly one `declaration uses 'sorry'` warning. The solution builds with `lake build LatticeHCAudit`. Then build `leanprover/comparator`, `lean4export` (at the tag of `lean-toolchain`), nanoda and landrun at the revisions pinned in [`.github/workflows/comparator.yml`](../.github/workflows/comparator.yml), and run:

```bash
COMPARATOR_LANDRUN=<landrun> COMPARATOR_LEAN4EXPORT=<lean4export> COMPARATOR_NANODA=<nanoda_bin> \
  lake env <comparator>/.lake/build/bin/comparator \
  LatticeHCAudit/GeneralHomogenization/comparator.json
```

The expected output is `Your solution is okay!`.
