# Lattice high-contrast homogenization

[![CI](https://github.com/nitromannitol/Lattice-High-Contrast-Homogenization/actions/workflows/build.yml/badge.svg?branch=main)](https://github.com/nitromannitol/Lattice-High-Contrast-Homogenization/actions/workflows/build.yml)
[![Comparator audit](https://github.com/nitromannitol/Lattice-High-Contrast-Homogenization/actions/workflows/comparator.yml/badge.svg?branch=main)](https://github.com/nitromannitol/Lattice-High-Contrast-Homogenization/actions/workflows/comparator.yml)

This repository contains a formalization in the Lean 4 proof assistant of Appendix A of [*Quantitative homogenization of the vertex-reinforced walk*](paper/vrjp.pdf). The paper is an AI-generated text and has no authors. Lean checks the main theorem of the appendix, Theorem A.1 on homogenization under local approximation, together with Propositions A.2 and A.3, Lemma A.4 and the weak-norm estimate that the paper takes from Armstrong and Kuusi. The Lean statement of Theorem A.1 that follows the paper carries one cited result as a hypothesis, `hSch`: the interior Schauder estimate of Gilbarg and Trudinger (Theorem 4.6, at unit scale), which the paper uses to bound the derivatives of the continuum solution. The repository also proves this estimate, and states and proves Theorem A.1 without the hypothesis. The companion repository [Vertex-Reinforced-Walk-Homogenization](https://github.com/nitromannitol/Vertex-Reinforced-Walk-Homogenization), which formalizes the whole paper, also proves Theorem A.1 without this hypothesis (`VRW.Unconditional.general_homogenization`), with the heat-kernel bounds of this repository.

## What the theorem says

Put a random positive conductance on each edge of the lattice $\mathbb Z^d$, $d\ge3$, and a random positive weight on each site. The conductances are *stationary*: their law does not change when the lattice is shifted. They may be very small or very large, which is the high-contrast regime: only moments of a fixed order are assumed, not upper or lower bounds. The theorem compares the lattice Dirichlet problem $L^2L_cu_L=mf_L$ in the box $U_L=(0,L)^d\cap\mathbb Z^d$, where $L_c$ is the operator of the conductances, $m$ the weights and $f_L(x)=f(x/L)$ for a smooth function $f$ supported in the unit cube $Q$, with the equation $-D\Delta u=f$ in $Q$. There are three hypotheses, with constants $M\ge2$ and $\gamma>0$:

- **(H1)** The laws of the conductances are invariant under the symmetries of the lattice, and the conductances, their inverses and the weights have moments of order $64(d+1)$ bounded by $M$.
- **(H2)** The conductances are close to conductances $c_R$ whose values on sets of edges at distance greater than $MR$ are independent, with an error of order $R^{-\gamma}$.
- **(H3)** The weights have mean one, and their fluctuations and the quadratic forms of the Green function weighted by them are bounded in terms of the kernel $(1+|x-y|)^{2-d}$.

**Theorem A.1.** The effective conductivity of the conductances is $D$ times the identity for a number $D\in[M^{-1},M]$. There are an exponent $\theta\in(0,1/2]$, depending on $d$ and $\gamma$, and a constant $C$, depending on $d$, $\gamma$ and $M$, such that for every $L\ge2$ and every $f$:

- the mean-square distance between $u_L(x)$ and $u(x/L)$ over the box, weighted by $m$, is at most $C\|f\|_{C^3}L^{-\theta/3}$, where $u=(-D\Delta_Q)^{-1}f$;
- the expected error of $L^{-(d+2)}(mf_L)^{\mathsf T}g_{U_L}(mf_L)$, where $g_{U_L}$ is the Dirichlet Green function of the box, as an approximation of $\int_Qf(-D\Delta_Q)^{-1}f$ is at most $C\|f\|_{C^3}^2L^{-\theta}$.

So on large scales the random lattice problem behaves like a problem with one constant conductance, with an algebraic rate. The other results are the steps of the proof. **Proposition A.2:** for conductances with a finite range of dependence $R$, the means of the coarse-grained matrices described below are $a_n$ and $b_n$ times the identity on the cube of side $3^n$, and the gap $a_n-b_n^{-1}$ decays like $3^{-\kappa(n-r_R)}$ beyond a scale $r_R$ of order $\log_3R$. **Proposition A.3:** under (H1) and (H2), the coarse-grained matrices of every cube of side $L$ are within $CL^{-\kappa_*}$ of $D$ and $D^{-1}$ times the identity in expectation. **Lemma A.4:** the effective conductivity is $D$ times the identity, with this $D$. **The weak-norm estimate:** the gap at scale $n$ is bounded by the variances of the coarse-grained matrices and by the decrease of the gap across the scales below $n$.

## The idea of the proof

The proof follows, on the lattice, the high-contrast homogenization argument of Armstrong and Kuusi. On each lattice cube there are two coarse-grained matrices, $A_\square$ from a Dirichlet problem with affine boundary values and $B_\square$ from a Neumann problem with a constant flux. For constant conductances $A_\square$ and $B_\square^{-1}$ coincide; in general $B_\square^{-1}\le A_\square$, and the difference measures how far the conductances are from a constant at the scale of the cube. For a finite range of dependence, a renormalization argument shows that the gap between the means decreases geometrically from one scale to the next (Proposition A.2). Its main input is the weak-norm estimate, which the paper states on the lattice and transcribes from Armstrong and Kuusi only in outline; Lean proves it in full. Hypothesis (H2) carries the rate over to the given conductances (Proposition A.3), and comparing the optimizers with the harmonic coordinate identifies the effective conductivity (Lemma A.4). Theorem A.1 then follows from a two-scale expansion. The optimizers on cubes of an intermediate side serve as local correctors and give a trial function and a trial flow, whose duality gap is small in expectation; the variational principles of Dirichlet and Thomson turn this into the two bounds. The expansion needs bounds on the derivatives of the continuum solution up to order four, which the paper takes from the interior Schauder estimate.

## What is formalized

The five results of Appendix A are these Lean theorems, each in its own file under [`LatticeHC/Frozen/`](LatticeHC/Frozen/), whose header quotes the paper and says how the statement reads it:

| Paper | Lean theorem | File |
|---|---|---|
| Theorem A.1 | `LatticeHC.Frozen.general_homogenization` | [`GeneralHomogenization.lean`](LatticeHC/Frozen/GeneralHomogenization.lean) |
| Proposition A.2 | `LatticeHC.Frozen.finite_range_rate` | [`FiniteRangeRate.lean`](LatticeHC/Frozen/FiniteRangeRate.lean) |
| Proposition A.3 | `LatticeHC.Frozen.coarse_grained_rate` | [`CoarseGrainedRate.lean`](LatticeHC/Frozen/CoarseGrainedRate.lean) |
| Lemma A.4 | `LatticeHC.Frozen.effective_conductivity` | [`EffectiveConductivity.lean`](LatticeHC/Frozen/EffectiveConductivity.lean) |
| The weak-norm estimate, displays (e:weak-input-hc) and (e:weak-input) | `LatticeHC.Frozen.weak_norm_input` | [`WeakNormInput.lean`](LatticeHC/Frozen/WeakNormInput.lean) |

The hypotheses (H1) to (H3) are the definitions `HypH1`, `HypH2` and `HypH3` of [`LatticeHC/Model/Hypotheses.lean`](LatticeHC/Model/Hypotheses.lean), and the objects of the statements are defined in [`LatticeHC/Model/`](LatticeHC/Model/).

**The one cited hypothesis.** `LatticeHC.Frozen.general_homogenization` takes the hypothesis `hSch : LatticeHC.External.SchauderInterior d`, stated in [`LatticeHC/External/SchauderInterior.lean`](LatticeHC/External/SchauderInterior.lean): for every Hölder exponent $\alpha\in(0,1)$ there is $C$ such that every $C^2$ function $u$ on $\mathbb R^d$ with $|u|\le K_0$, $|\Delta u|\le K_1$ and $[\Delta u]_\alpha\le K_1$ on a ball of radius 2 satisfies $\|D^2u\|\le C(K_0+K_1)$ on the concentric ball of radius 1. This is a weak form of Gilbarg and Trudinger, Theorem 4.6, at unit scale. The other four theorems take no hypothesis beyond those of the paper. The hypothesis is discharged in two ways:

| Result | Lean theorem | File |
|---|---|---|
| The interior Schauder estimate, for every $d$ | `LatticeHC.schauderInterior` | [`Support/Schauder/Interior.lean`](LatticeHC/Support/Schauder/Interior.lean) |
| Theorem A.1 without the hypothesis `hSch` | `LatticeHC.general_homogenization_unconditional` | [`Support/GeneralUnconditional.lean`](LatticeHC/Support/GeneralUnconditional.lean) |

The first proves the estimate with the heat kernel. The second has the statement of `LatticeHC.Frozen.general_homogenization` with `hSch` deleted and nothing else changed, which a Lean `example` in the same file checks. Its proof does not use the Schauder estimate: a bound on the Hessian from the heat semigroup ([`Support/Heat/HessianBound.lean`](LatticeHC/Support/Heat/HessianBound.lean)) replaces the two places where the proof of Theorem A.1 uses it.

The other results that the paper cites in Appendix A are also proved here: the weak-norm estimate of Armstrong and Kuusi, in its lattice form, and the weighted Sobolev inequality (e:weighted-Sobolev) of Andres, Deuschel and Slowik, in [`Support/Analysis/WeightedSobolev.lean`](LatticeHC/Support/Analysis/WeightedSobolev.lean). The bounds on the lattice Green function come from the [Lattice-Probability](https://github.com/nitromannitol/Lattice-Probability) library, at a pinned revision. [CORRESPONDENCE.md](CORRESPONDENCE.md) gives the conventions of the transcription, the Lean declarations for the other displays of Appendix A, and the places where the Lean proofs depart from the paper.

## Checking the proofs

- **No `sorry`.** The library contains no `sorry`, `admit` or `axiom`, and the CI build fails on any warning. The comparator challenge has one intentional `sorry` in place of the proof, and the matching solution gives the proof.
- **Standard axioms only.** [`scripts/check_axioms.py`](scripts/check_axioms.py) prints the axioms of the five theorems of Appendix A, of `LatticeHC.schauderInterior` and of `LatticeHC.general_homogenization_unconditional`, and fails on any axiom other than `propext`, `Classical.choice` and `Quot.sound`, and on a missing report. A hypothesis such as `hSch` is not an axiom and does not appear in these reports; it appears in the statement.
- **Independent check of the statement.** [`Challenge.lean`](LatticeHCAudit/GeneralHomogenization/Challenge.lean), about 500 lines, imports only Mathlib and restates Theorem A.1, in the form of `LatticeHC.Frozen.general_homogenization` with the hypothesis `hSch`, with every definition it uses. [`Solution.lean`](LatticeHCAudit/GeneralHomogenization/Solution.lean) proves it from the library. [leanprover/comparator](https://github.com/leanprover/comparator) checks that the two statements agree and that only the standard axioms are used, and replays the proof through the Lean kernel and the independent kernel nanoda. [`LatticeHCAudit/README.md`](LatticeHCAudit/README.md) describes the pair.
- **The hypotheses can be met.** [`LatticeHC/Support/Guards/`](LatticeHC/Support/Guards/) applies the five theorems to independent conductances equal to $2$ or $1/2$ with probability $1/2$ each, with every hypothesis proved (for Theorem A.1, `LatticeHC.frozen_general_fires_on_two_point_law`). For this law the gap and the variances of the coarse-grained matrices are positive at every scale (`LatticeHC.witness_gap_pos`, `LatticeHC.coarseDeviation_witness_pos`), so the statements are not vacuous.
- **Continuous integration.** The **CI** workflow builds the library, fails on any warning, runs the axiom check and builds the comparator files. It runs on every push to `main` that changes the Lean code or the build configuration. The **Comparator audit** workflow runs the comparator after each successful CI run, with the build that CI saved.

## Building

Install [elan](https://github.com/leanprover/elan), then run, from the repository root:

```sh
lake exe cache get   # download the compiled Mathlib
lake build           # build Lattice-Probability and the library
```

On four cores the build takes about fifteen minutes after the download, Lattice-Probability included, and prints no warnings. The Lean version is fixed in [lean-toolchain](lean-toolchain), and Mathlib and Lattice-Probability are pinned in [lakefile.lean](lakefile.lean) and [lake-manifest.json](lake-manifest.json); do not run `lake update`. `import LatticeHC` loads the definitions and the five theorems of Appendix A; the two results on the Schauder estimate are in `LatticeHC.Support.Schauder.Interior` and `LatticeHC.Support.GeneralUnconditional`. [CONTRIBUTING.md](CONTRIBUTING.md) explains how to run the axiom check and the comparator.

## What is where

| Path | Contents |
|---|---|
| [paper](paper) | The paper: PDF, LaTeX source and bibliography |
| [LatticeHC/Model](LatticeHC/Model) | The definitions the statements use: edges and boxes, the operator $L_c$ and its Dirichlet Green function, the coarse-grained matrices, the effective conductivity, the continuum objects and the hypotheses (H1) to (H3) |
| [LatticeHC/Frozen](LatticeHC/Frozen) | The five theorems of Appendix A, one per file |
| [LatticeHC/External](LatticeHC/External) | The interior Schauder estimate, in the form in which Theorem A.1 cites it |
| [LatticeHC/Support](LatticeHC/Support) | The proofs. `AppendixA` holds the coarse-grained matrices and the proofs of Propositions A.2 and A.3 and Lemma A.4, `WeakNorm` the weak-norm estimate, `TwoScale` the two-scale expansion behind Theorem A.1, `Heat` and `Schauder` the heat-kernel bounds and the Schauder estimate, `Analysis` the Sobolev and Poincaré inequalities, `Lattice` facts about lattice cubes, and `Guards` the laws that satisfy every hypothesis |
| [LatticeHCAudit](LatticeHCAudit) | The restatement of Theorem A.1 with Mathlib alone, and its solution |
| [CORRESPONDENCE.md](CORRESPONDENCE.md) | The paper, statement by statement, with its Lean declarations |
| [scripts](scripts) | The axiom check |

## How this was built

The Lean code was written by AI models: Claude Opus 5.5, Claude Opus 5, Claude Sonnet 5.5, Claude Sonnet 5 and Claude Fable 5.1 from Anthropic, and DeepSeek v4.1 Flash, working in Claude Code and the Pi agent harness under human direction. The Lean statements of the five results of Appendix A were compared with the paper by agents that did not write them. Every proof is checked by the Lean kernel. The models, tooling and review status are disclosed in [`formalization.yaml`](formalization.yaml), following the [mathlib-initiative](https://github.com/mathlib-initiative/formalization.yaml) standard.

## Citation

The paper is an AI-generated text. Do not cite it as a paper by the people who directed the models. Cite it as:

> AI-generated text. *Quantitative homogenization of the vertex-reinforced walk.* Main results checked in Lean. Version of 16 December 2026. https://github.com/nitromannitol/Vertex-Reinforced-Walk-Homogenization

```bibtex
@misc{vrw-homogenization,
  author       = {{AI-generated text}},
  title        = {Quantitative homogenization of the vertex-reinforced walk},
  howpublished = {\url{https://github.com/nitromannitol/Vertex-Reinforced-Walk-Homogenization}},
  note         = {Main results checked in Lean. Version of 16 December 2026},
  year         = {2026}
}
```

To cite this formalization of Appendix A, give its URL, https://github.com/nitromannitol/Lattice-High-Contrast-Homogenization. [`CITATION.cff`](CITATION.cff) has the details. The library is built on [Lean 4](https://lean-lang.org), [Mathlib](https://github.com/leanprover-community/mathlib4) and [Lattice-Probability](https://github.com/nitromannitol/Lattice-Probability).

## License

Apache License 2.0; see [`LICENSE`](LICENSE).
