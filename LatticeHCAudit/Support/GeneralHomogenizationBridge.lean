import Mathlib
import LatticeHC.Frozen.GeneralHomogenization
import LatticeHCAudit.GeneralHomogenization.SolutionBasic

/-!
# Comparator bridge: `LatticeHCAudit.GeneralHomogenization` vocabulary → repository

This file connects the statement-audit vocabulary of
`LatticeHCAudit/GeneralHomogenization/Challenge.lean` (copied verbatim into
`LatticeHCAudit/GeneralHomogenization/SolutionBasic.lean`, which imports only Mathlib) to the
objects of the repository `LatticeHC` and of the `lattice-probability` package, so that
`LatticeHCAudit/GeneralHomogenization/Solution.lean` is literal gluing.

**It is imported by the `Solution` file only.**  The `Challenge` and `SolutionBasic` files must
stay Mathlib-only: a repository import inside the vocabulary changes instance elaboration there
and breaks the comparator's constant-by-constant closure check.

The audit vocabulary is already definitionally equal to the repository's: `Site` is
`Fin d → ℤ` on both sides, and every definition is a token-for-token copy, so each bridge in
the first block is `rfl`.  The sole structure is `LatticeAction`, the measure-preserving action of
`ℤ^d`.  It carries data (the maps `τ_x`), so it cannot be bridged by an `Iff`: the two copies are
different types.  `toRepo` converts an audit action into the repository's, field by field, and
the definitions that mention the action (`IsStationary`, `stationaryGrad`, `gradientSubspace`,
`correctedField`, `effConductivity`) agree with the repository's at `toRepo τ` by `rfl`: the
fields of `toRepo τ` are the fields of `τ`, and the proofs inside the definitions are irrelevant.
-/

namespace LatticeHCAudit
namespace Support
namespace GeneralHomogenizationBridge

open MeasureTheory
open LatticeHC.StatementAudit.GeneralHomogenization

/-! ## The definitions that do not mention the action -/

/-- The audit `Site` is definitionally the `lattice-probability` package's `LatticeProb.Site`. -/
theorem site_eq : @Site = @LatticeProb.Site := rfl

/-- The audit `unit` is definitionally the `lattice-probability` package's `LatticeProb.unit`. -/
theorem unit_eq : @unit = @LatticeProb.unit := rfl

/-- The audit `supNorm` is definitionally the `lattice-probability` package's
`LatticeProb.supNorm`. -/
theorem supNorm_eq : @supNorm = @LatticeProb.supNorm := rfl

/-- The audit `euclidNorm` is definitionally the `lattice-probability` package's
`LatticeProb.euclidNorm`. -/
theorem euclidNorm_eq : @euclidNorm = @LatticeProb.euclidNorm := rfl

/-- The audit `openBox` is definitionally the repository's `LatticeHC.openBox`. -/
theorem openBox_eq : @openBox = @LatticeHC.openBox := rfl

/-- The audit `Edge` is definitionally the repository's `LatticeHC.Edge`. -/
theorem edge_eq : @Edge = @LatticeHC.Edge := rfl

/-- The audit `Edge.src` is definitionally the repository's `LatticeHC.Edge.src`. -/
theorem edgeSrc_eq : @Edge.src = @LatticeHC.Edge.src := rfl

/-- The audit `Edge.tgt` is definitionally the repository's `LatticeHC.Edge.tgt`. -/
theorem edgeTgt_eq : @Edge.tgt = @LatticeHC.Edge.tgt := rfl

/-- The audit `toEuc` is definitionally the repository's `LatticeHC.toEuc`. -/
theorem toEuc_eq : @toEuc = @LatticeHC.toEuc := rfl

/-- The audit `shiftEdgeField` is definitionally the repository's `LatticeHC.shiftEdgeField`. -/
theorem shiftEdgeField_eq : @shiftEdgeField = @LatticeHC.shiftEdgeField := rfl

/-- The audit `IsEdgeShiftStationary` is definitionally the repository's
`LatticeHC.IsEdgeShiftStationary`. -/
theorem isEdgeShiftStationary_eq : @IsEdgeShiftStationary = @LatticeHC.IsEdgeShiftStationary := rfl

/-- The audit `permuteSite` is definitionally the repository's `LatticeHC.permuteSite`. -/
theorem permuteSite_eq : @permuteSite = @LatticeHC.permuteSite := rfl

/-- The audit `permuteEdge` is definitionally the repository's `LatticeHC.permuteEdge`. -/
theorem permuteEdge_eq : @permuteEdge = @LatticeHC.permuteEdge := rfl

/-- The audit `reflectSite` is definitionally the repository's `LatticeHC.reflectSite`. -/
theorem reflectSite_eq : @reflectSite = @LatticeHC.reflectSite := rfl

/-- The audit `reflectEdge` is definitionally the repository's `LatticeHC.reflectEdge`. -/
theorem reflectEdge_eq : @reflectEdge = @LatticeHC.reflectEdge := rfl

/-- The audit `IsPointSymmetric` is definitionally the repository's `LatticeHC.IsPointSymmetric`. -/
theorem isPointSymmetric_eq : @IsPointSymmetric = @LatticeHC.IsPointSymmetric := rfl

/-- The audit `supDist` is definitionally the repository's `LatticeHC.supDist`. -/
theorem supDist_eq : @supDist = @LatticeHC.supDist := rfl

/-- The audit `PairwiseFar` is definitionally the repository's `LatticeHC.PairwiseFar`. -/
theorem pairwiseFar_eq : @PairwiseFar = @LatticeHC.PairwiseFar := rfl

/-- The audit `FiniteRange` is definitionally the repository's `LatticeHC.FiniteRange`. -/
theorem finiteRange_eq : @FiniteRange = @LatticeHC.FiniteRange := rfl

/-- The audit `condLaplacian` is definitionally the repository's `LatticeHC.condLaplacian`. -/
theorem condLaplacian_eq : @condLaplacian = @LatticeHC.condLaplacian := rfl

/-- The audit `condLaplacianU` is definitionally the repository's `LatticeHC.condLaplacianU`. -/
theorem condLaplacianU_eq : @condLaplacianU = @LatticeHC.condLaplacianU := rfl

/-- The audit `dirichletGreen` is definitionally the repository's `LatticeHC.dirichletGreen`. -/
theorem dirichletGreen_eq : @dirichletGreen = @LatticeHC.dirichletGreen := rfl

/-- The audit `kernelForm` is definitionally the repository's `LatticeHC.kernelForm`. -/
theorem kernelForm_eq : @kernelForm = @LatticeHC.kernelForm := rfl

/-- The audit `momentExp` is definitionally the repository's `LatticeHC.momentExp`. -/
theorem momentExp_eq : @momentExp = @LatticeHC.momentExp := rfl

/-- The audit `ratioExp` is definitionally the repository's `LatticeHC.ratioExp`. -/
theorem ratioExp_eq : @ratioExp = @LatticeHC.ratioExp := rfl

/-- The audit `HypH1` is definitionally the repository's `LatticeHC.HypH1`. -/
theorem hypH1_eq : @HypH1 = @LatticeHC.HypH1 := rfl

/-- The audit `HypH2` is definitionally the repository's `LatticeHC.HypH2`. -/
theorem hypH2_eq : @HypH2 = @LatticeHC.HypH2 := rfl

/-- The audit `HypH3` is definitionally the repository's `LatticeHC.HypH3`. -/
theorem hypH3_eq : @HypH3 = @LatticeHC.HypH3 := rfl

/-- The audit `Euc` is definitionally the repository's `LatticeHC.Euc`. -/
theorem euc_eq : @Euc = @LatticeHC.Euc := rfl

/-- The audit `unitCube` is definitionally the repository's `LatticeHC.unitCube`. -/
theorem unitCube_eq : @unitCube = @LatticeHC.unitCube := rfl

/-- The audit `c3Norm` is definitionally the repository's `LatticeHC.c3Norm`. -/
theorem c3Norm_eq : @c3Norm = @LatticeHC.c3Norm := rfl

/-- The audit `sineMode` is definitionally the repository's `LatticeHC.sineMode`. -/
theorem sineMode_eq : @sineMode = @LatticeHC.sineMode := rfl

/-- The audit `dirichletEigenvalue` is definitionally the repository's
`LatticeHC.dirichletEigenvalue`. -/
theorem dirichletEigenvalue_eq : @dirichletEigenvalue = @LatticeHC.dirichletEigenvalue := rfl

/-- The audit `sineCoeff` is definitionally the repository's `LatticeHC.sineCoeff`. -/
theorem sineCoeff_eq : @sineCoeff = @LatticeHC.sineCoeff := rfl

/-- The audit `dirichletInverse` is definitionally the repository's `LatticeHC.dirichletInverse`. -/
theorem dirichletInverse_eq : @dirichletInverse = @LatticeHC.dirichletInverse := rfl

/-- The audit `dirichletForm` is definitionally the repository's `LatticeHC.dirichletForm`. -/
theorem dirichletForm_eq : @dirichletForm = @LatticeHC.dirichletForm := rfl

/-- The audit `sqrtWeighted` is definitionally the repository's `LatticeHC.sqrtWeighted`. -/
theorem sqrtWeighted_eq : @sqrtWeighted = @LatticeHC.sqrtWeighted := rfl

/-- The audit `Sobolev.Space` is definitionally the `lattice-probability` package's
`LatticeProb.Sobolev.Space`. -/
theorem sobolevSpace_eq : @Sobolev.Space = @LatticeProb.Sobolev.Space := rfl

/-- The audit `Sobolev.IsTestFn` is definitionally the `lattice-probability` package's
`LatticeProb.Sobolev.IsTestFn`. -/
theorem sobolevIsTestFn_eq : @Sobolev.IsTestFn = @LatticeProb.Sobolev.IsTestFn := rfl

/-- The audit `SchauderInterior` is definitionally the repository's
`LatticeHC.External.SchauderInterior`. -/
theorem schauderInterior_eq : @SchauderInterior = @LatticeHC.External.SchauderInterior := rfl

/-! ## The measure-preserving action -/

/-- The audit action as the repository's action: the same maps `τ_x` with the same laws. -/
def toRepo {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (τ : LatticeAction d μ) :
    LatticeHC.LatticeAction d μ where
  act := τ.act
  act_zero := τ.act_zero
  act_add := τ.act_add
  measurable_act := τ.measurable_act
  map_act := τ.map_act

/-- The repository's action as the audit action. -/
def ofRepo {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (τ : LatticeHC.LatticeAction d μ) : LatticeAction d μ where
  act := τ.act
  act_zero := τ.act_zero
  act_add := τ.act_add
  measurable_act := τ.measurable_act
  map_act := τ.map_act

/-- Converting an audit action to the repository's with `toRepo` and back returns the original
action. -/
theorem ofRepo_toRepo {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (τ : LatticeAction d μ) : ofRepo (toRepo τ) = τ := rfl

/-- Converting a repository action to the audit's and back with `toRepo` returns the original
action. -/
theorem toRepo_ofRepo {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (τ : LatticeHC.LatticeAction d μ) : toRepo (ofRepo τ) = τ := rfl

/-- The translation maps of `toRepo τ` are those of `τ`. -/
theorem act_toRepo {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (τ : LatticeAction d μ) : (toRepo τ).act = τ.act := rfl

/-- Stationarity under the audit action is stationarity under the repository's. -/
theorem isStationary_iff {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (τ : LatticeAction d μ) (c : Ω → Edge d → ℝ) :
    IsStationary τ c ↔ LatticeHC.IsStationary (toRepo τ) c := Iff.rfl

/-- The audit `stationaryGrad` at `τ` is the repository's `LatticeHC.stationaryGrad` at
`toRepo τ`. -/
theorem stationaryGrad_eq {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (τ : LatticeAction d μ) (φ : Ω → ℝ) :
    stationaryGrad τ φ = LatticeHC.stationaryGrad (toRepo τ) φ := rfl

/-- The audit `gradientSubspace` at `τ` is the repository's `LatticeHC.gradientSubspace` at
`toRepo τ`. -/
theorem gradientSubspace_eq {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (τ : LatticeAction d μ) (c : Ω → Edge d → ℝ) (hcm : ∀ e, Measurable fun ω => c ω e)
    (hc : ∀ j, Integrable (fun ω => c ω (0, j)) μ) :
    gradientSubspace τ c hcm hc = LatticeHC.gradientSubspace (toRepo τ) c hcm hc := rfl

/-- The audit `correctedField` at `τ` is the repository's `LatticeHC.correctedField` at
`toRepo τ`. -/
theorem correctedField_eq {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (τ : LatticeAction d μ) (c : Ω → Edge d → ℝ) (hcm : ∀ e, Measurable fun ω => c ω e)
    (hc : ∀ j, Integrable (fun ω => c ω (0, j)) μ) (p : Fin d → ℝ) :
    correctedField τ c hcm hc p = LatticeHC.correctedField (toRepo τ) c hcm hc p := rfl

/-- The effective conductivity of the challenge at `τ` is the repository's at `toRepo τ`. -/
theorem effConductivity_eq {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (τ : LatticeAction d μ) (c : Ω → Edge d → ℝ) (hcm : ∀ e, Measurable fun ω => c ω e)
    (hc : ∀ j, Integrable (fun ω => c ω (0, j)) μ) :
    effConductivity τ c hcm hc = LatticeHC.effConductivity (toRepo τ) c hcm hc := rfl

end GeneralHomogenizationBridge
end Support
end LatticeHCAudit
