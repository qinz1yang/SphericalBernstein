import Cartan.Lib.FoldedPrescribedCylinderPullback
import Cartan.Lib.BindingMeridianBlockAlgebra

noncomputable section

namespace Cartan.FoldedFrozenJetWindow

open Folded SharpContinuation

abbrev fittedSection (moving : MovingData) (dim : ℕ) :=
  roundSection moving (fittedRows moving (parameter dim))

def Regular (site : Coords 3) : Prop :=
  site 1 ∈ Set.Ioo (0 : ℝ) (Real.pi / 6) ∧ |site 2| < 1 / 2 ^ 22

def window (radius : ℝ) : Set (Coords 3) := {site | |site 0| ≤ radius ∧ Regular site}

def numerator (dim : ℕ) (sectionMap : Field (Vec 4)) (site : Coords 3) : ℝ :=
  FoldedContactNormalVariation.parallelWeight (parameter dim) sectionMap (site 0) (site 1) 0 *
    FoldedContactNormalVariation.graphTrace dim sectionMap 0 (site 0) (site 1)

def reciprocalRatio (param : ℝ) (sectionMap : Field (Vec 4)) (site : Coords 3) : ℝ :=
  (FoldedAngularSpliceAssembly.ratio param sectionMap (site 0) (site 1) (site 2))⁻¹

def activeCometric (param : ℝ) (sectionMap : Field (Vec 4)) (site : Coords 3) :
    Fin 3 → Fin 3 → ℝ :=
  let metric := tubeMetric (sectionSlice sectionMap) param (BindingMeridianBlockAlgebra.extend site)
  fun row col => metric⁻¹ (row.castAdd 3) (col.castAdd 3)

def BoundedControl {Space : Type*} [NormedAddCommGroup Space] (moving : MovingData) (dim : ℕ)
    (radius : ℝ) (field : Field (Vec 4) → Coords 3 → Space) : Prop :=
  (∃ bound : ℝ, ∀ site ∈ window radius, ‖field (fittedSection moving dim) site‖ ≤ bound) ∧
    ∀ error : ℝ, 0 < error → FineCenters moving dim (fun rows _ => ∀ site ∈ window radius,
      ‖field (roundSection moving rows) site - field (fittedSection moving dim) site‖ ≤ error)

def FirstJetControl (moving : MovingData) (dim : ℕ) (radius : ℝ)
    (field : Field (Vec 4) → Coords 3 → ℝ) : Prop :=
  BoundedControl moving dim radius (fun sectionMap site =>
    (field sectionMap site, coordinateDeriv (field sectionMap) site)) ∧
  (∀ site ∈ window radius, DifferentiableAt ℝ (field (fittedSection moving dim)) site) ∧
    FineCenters moving dim (fun rows _ => ∀ site ∈ window radius,
      DifferentiableAt ℝ (field (roundSection moving rows)) site)

def readings (dim : ℕ) (sectionMap : Field (Vec 4)) (site : Coords 3) : ℝ × ℝ :=
  let frozen := FoldedSlabPrescribedForce.frozenForce dim sectionMap
  let coord := BindingMeridianBlockAlgebra.extend site
  let covector := coordinateDeriv (fun pos : Coords 6 => frozen (pos 0) (pos 1) (pos 2)) coord
  (|frozen (site 0) (site 1) (site 2)|,
    Real.sqrt (quadratic (tubeMetric (sectionSlice sectionMap) (parameter dim) coord)⁻¹ covector))

end Cartan.FoldedFrozenJetWindow
