import Lake

open Lake DSL

package «lattice-high-contrast-homogenization» where

require «lattice-probability» from git
  "https://github.com/nitromannitol/Lattice-Probability.git" @ "b617769368d5cd11b5b2b43a16e72ff674da0a06"

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "81a5d257c8e410db227a6665ed08f64fea08e997"

/-- The comparator audit surface (`LatticeHCAudit/*/Challenge.lean`,
`LatticeHCAudit/*/Solution.lean`).  Deliberately **not** a default target: it builds only on
demand (`lake build LatticeHCAudit`), so the ordinary project build is unchanged. -/
lean_lib «LatticeHCAudit» where
  globs := #[.submodules `LatticeHCAudit]
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩,
    ⟨`linter.unusedVariables, true⟩,
    ⟨`linter.unusedSectionVars, true⟩,
    ⟨`linter.unusedSimpArgs, true⟩,
    ⟨`linter.unnecessarySimpa, true⟩,
    ⟨`linter.deprecated, true⟩
  ]

@[default_target]
lean_lib «LatticeHC» where
  globs := #[.andSubmodules `LatticeHC]
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩,
    ⟨`linter.unusedVariables, true⟩,
    ⟨`linter.unusedSectionVars, true⟩,
    ⟨`linter.unusedSimpArgs, true⟩,
    ⟨`linter.unnecessarySimpa, true⟩,
    ⟨`linter.deprecated, true⟩
  ]
