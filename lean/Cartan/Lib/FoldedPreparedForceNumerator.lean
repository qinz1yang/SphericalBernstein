import Cartan.Lib.FoldedTubeVolumeJets
import Cartan.Lib.FoldedPrescribedIncrementBalance

noncomputable section

open Set

namespace Cartan.FoldedPreparedForceNumerator

open Folded FoldedCenterPreparation SharpContinuation FoldedContactNormalVariation
open FoldedAngularSpliceAssembly FoldedPrescribedCylinderPullback FoldedTubeVolumeJets

attribute [local irreducible] roundSection sectionBeta sectionSlice physicalGeometry
set_option maxHeartbeats 1800000

def numerator (dim : ℕ) (sectionMap : Field (Vec 4)) (time label : ℝ) : ℝ :=
  parallelWeight (parameter dim) sectionMap time label 0 * graphTrace dim sectionMap 0 time label

theorem error_eq_flux_sub {moving : MovingData} {dim : ℕ} (dimension : 8 ≤ dim)
    (tube : BufferedTube moving (parameter dim)) {rows : BandRows}
    (buffer : SectionBuffer (roundSection moving rows)) (force : Vec (dim + 6) → ℝ) (axis : Vec dim)
    (coord : Coords 6) (inside : coord 1 ∈ Ioo (0 : ℝ) (Real.pi / 6)) :
    let sectionMap := roundSection moving rows
    volumeError (parameter dim) sectionMap force axis coord = chartLift (ratio (parameter dim) sectionMap) coord *
      chartLift (sampledForce (parameter dim) sectionMap axis force) coord - numerator dim sectionMap (coord 0) (coord 1) := by
  intro sectionMap
  unfold numerator
  rw [FoldedPrescribedIncrementBalance.weighted_zero_graph dimension tube buffer (coord 0) (coord 1) inside]
  let radius := Real.sqrt (1 - (center (parameter dim) sectionMap (coord 0) (coord 1) 2) ^ 2)
  let jac := chartLift (ratio (parameter dim) sectionMap) coord
  let value := force (meridianPoint axis (sample (parameter dim) sectionMap (coord 0) (coord 1) (coord 2)))
  let initial := FoldedAngularSpliceAssembly.trace dim (parameter dim) sectionMap (coord 0) (coord 1)
  change radius * (jac * value - initial) = jac * (radius * value) - radius * initial
  ring

theorem numerator_eq_sample_zero {moving : MovingData} {dim : ℕ} (dimension : 8 ≤ dim)
    (tube : BufferedTube moving (parameter dim)) {rows : BandRows}
    (buffer : SectionBuffer (roundSection moving rows)) {force : Vec (dim + 6) → ℝ} {tolerance : ℝ}
    (ready : preparedCenter moving dim tolerance rows force) {axis : Vec dim} (unit : ‖axis‖ = 1)
    (time label : ℝ) (inside : label ∈ Ioo (0 : ℝ) (Real.pi / 6)) :
    let sectionMap := roundSection moving rows
    numerator dim sectionMap time label = sampledForce (parameter dim) sectionMap axis force time label 0 := by
  intro sectionMap
  obtain ⟨_, _, _, _, _, _, _, estimates⟩ := ready
  let base : Coords 6 := ![time, label, 0, 0, 0, 0]
  have zero := (estimates axis unit time label 0 inside (by norm_num)).1
  have eqn := error_eq_flux_sub dimension tube buffer force axis base inside
  change volumeError (parameter dim) sectionMap force axis base = ratio (parameter dim) sectionMap time label 0 *
    sampledForce (parameter dim) sectionMap axis force time label 0 - numerator dim sectionMap time label at eqn
  have one : ratio (parameter dim) sectionMap time label 0 = 1 := by simp [ratio]
  rw [show volumeError (parameter dim) sectionMap force axis base = 0 from zero, one, one_mul] at eqn
  exact (sub_eq_zero.mp eqn.symm).symm

end Cartan.FoldedPreparedForceNumerator
