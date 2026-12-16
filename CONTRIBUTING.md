# Contributing and building

This repository is the formalization of a finished text, but issues and pull requests are welcome, in particular reports of a statement that does not say what the paper says.

## Building

```bash
lake exe cache get          # the compiled Mathlib
lake build                  # Lattice-Probability and the library
lake build LatticeHCAudit   # the comparator files
```

The toolchain is pinned in `lean-toolchain` and managed by [elan](https://github.com/leanprover/elan). Mathlib and the [Lattice-Probability](https://github.com/nitromannitol/Lattice-Probability) library are pinned to exact commits in `lakefile.lean` and `lake-manifest.json`; Lake places them under `.lake/packages/`. Do not edit their sources here: new results go under `LatticeHC/`. The library must build with **no warnings**. The only file with a `sorry` is the comparator challenge `LatticeHCAudit/GeneralHomogenization/Challenge.lean`, with exactly one, in place of the proof.

`lake build` builds the default target, the library `LatticeHC`. The comparator files `LatticeHCAudit` are built only on request. To rebuild only this project, delete its build output under `.lake/build/lib/lean/LatticeHC` and `.lake/build/ir/LatticeHC` and run `lake build` again; `lake clean` also deletes the builds of Mathlib and Lattice-Probability. Lake rebuilds a module when its content changes, so `touch` does not force a rebuild.

## The axiom check

```bash
lake build
python3 scripts/check_axioms.py
```

The script writes a Lean file that imports `LatticeHC` and `LatticeHC.Support` and runs `#print axioms` on the five theorems of Appendix A, on `LatticeHC.schauderInterior` and on `LatticeHC.general_homogenization_unconditional`. It runs the file with `lake env lean`, and fails on `sorryAx`, on any axiom other than `propext`, `Classical.choice` and `Quot.sound`, on a warning or an error, and on a missing, unexpected or duplicate report. `python3 scripts/check_axioms.py --probe` prints the file, and `python3 scripts/check_axioms.py LOG` checks a saved output of it. A new main result must be added to the list in the script.

## Conventions for Lean files

- No `sorry`, `admit`, `native_decide`, new `axiom`, `implemented_by`, `extern` or `unsafe`, and no `set_option maxHeartbeats`.
- Statements follow the paper. Refer to the paper by its numbering and its labels, to a step of a proof by its step, and never by a line number.
- The five theorems of Appendix A are in `LatticeHC/Frozen/`, one per file, between the comment lines `FROZEN-STATEMENT-BEGIN` and `FROZEN-STATEMENT-END`. Do not change a statement without checking it against the paper. The statement of Theorem A.1 is also copied in the comparator challenge.
- The definitions used by the statements are in `LatticeHC/Model/`. A change to a definition that the comparator challenge copies must be copied verbatim into `Challenge.lean` and `SolutionBasic.lean`, or the comparator fails.
- A new module goes under `LatticeHC/` and into the aggregate file of its folder, such as `LatticeHC/Support/TwoScale.lean`. The library target includes every module under `LatticeHC/`.

## The comparator

`LatticeHCAudit/GeneralHomogenization/` has a Mathlib-only `Challenge.lean`, its vocabulary copied verbatim in `SolutionBasic.lean`, a `Solution.lean` that proves the statement from the library through the bridge in `LatticeHCAudit/Support/`, and a `comparator.json` that permits exactly `propext`, `Classical.choice` and `Quot.sound`. After editing `Challenge.lean` or `SolutionBasic.lean`, run `bash LatticeHCAudit/check_standalone.sh --vocabulary`: the two vocabulary blocks must stay identical. [`LatticeHCAudit/README.md`](LatticeHCAudit/README.md) describes the pair and how to run the comparator, which needs Linux because of the landrun sandbox.

## Using the results in another Lean project

Add the package `lattice-high-contrast-homogenization` to the `lakefile.lean` of the other project, at a commit, not a branch:

```lean
require «lattice-high-contrast-homogenization» from git
  "https://github.com/nitromannitol/Lattice-High-Contrast-Homogenization.git" @ "<commit>"
```

The Lean toolchain and the revisions of Mathlib and Lattice-Probability must equal those of this repository. The five theorems of Appendix A are `LatticeHC.Frozen.general_homogenization`, `finite_range_rate`, `coarse_grained_rate`, `effective_conductivity` and `weak_norm_input`, in the modules `LatticeHC.Frozen.GeneralHomogenization`, `FiniteRangeRate`, `CoarseGrainedRate`, `EffectiveConductivity` and `WeakNormInput`; `import LatticeHC.Frozen` brings in all five. Theorem A.1 without its hypothesis is `LatticeHC.general_homogenization_unconditional` in `LatticeHC.Support.GeneralUnconditional`, and the proof of that hypothesis is `LatticeHC.schauderInterior` in `LatticeHC.Support.Schauder.Interior`. The constants of the theorems are chosen before the probability space, so they are uniform over the laws.

The statements use the objects of Lattice-Probability unchanged, such as `LatticeProb.Site d`, `LatticeProb.unit`, `LatticeProb.supNorm` and `LatticeProb.Sobolev.IsTestFn`, so terms from the two libraries agree without conversion. This package adds, in the namespace `LatticeHC`, the edges `Edge d`, `LatticeAction`, `IsStationary`, `HypH1`, `HypH2`, `HypH3`, `IsFiniteRangeLaw`, `condLaplacian`, `dirichletGreen`, `coarseA`, `coarseB`, `effConductivity`, `Euc d`, `unitCube d`, `dirichletInverse`, `dirichletForm` and `c3Norm`.

## Continuous integration

`.github/workflows/build.yml` builds the library on a GitHub-hosted runner, rejects any warning, runs the axiom check, builds the comparator files and checks the vocabulary blocks. It runs on pushes to `main` that change code or build configuration, and on manual dispatch. Mathlib comes from its cache, and the builds of this library and of Lattice-Probability are kept in the Actions cache, so a push rebuilds only what changed. `.github/workflows/comparator.yml` runs after each successful CI run, on the commit that CI built and with the builds that CI saved: it builds the pinned comparator, lean4export, nanoda and landrun, checks that the landrun sandbox refuses a write outside it, and runs every pair with the Lean kernel and nanoda.
