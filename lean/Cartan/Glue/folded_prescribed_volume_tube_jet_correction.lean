import Cartan.Spec.folded_prescribed_volume_tube_jet_correction
import Cartan.Spec.folded_volume_ratio_inner_lower
import Cartan.Spec.folded_volume_ratio_axial_derivative
import Cartan.Spec.folded_volume_ratio_binding_derivative
import Cartan.Spec.folded_volume_ratio_compact_derivative
import Cartan.Spec.folded_volume_force_jet_balance
import Cartan.Spec.folded_tube_quotient_estimate

namespace Cartan.Glue

open Folded FoldedAngularSpliceAssembly FoldedCenterPreparation FoldedPrescribedCylinderPullback
open FoldedSlabPrescribedForce FoldedTubeVolumeJets SharpContinuation

attribute [local irreducible] roundSection fittedRows sectionSlice tubeMetric parameter ratio volumeError
  sampledForce frozenForce quadratic coordinateDeriv

set_option maxHeartbeats 2000000 in
theorem folded_prescribed_volume_tube_jet_correction :
    Spec.folded_volume_ratio_inner_lower → Spec.folded_volume_ratio_axial_derivative →
    Spec.folded_volume_ratio_binding_derivative → Spec.folded_volume_ratio_compact_derivative →
    Spec.folded_volume_force_jet_balance → Spec.folded_tube_quotient_estimate →
    Spec.folded_prescribed_volume_tube_jet_correction := by
  intro lower axial binding compact balance quotient moving dim dimension param tube cylinder loss positive
  obtain ⟨left, leftBound, leftNonneg, leftFine⟩ := axial moving dim dimension tube
  obtain ⟨right, rightBound, _, rightFine⟩ := binding moving dim dimension tube
  obtain ⟨middleBound, _, middleFine⟩ := compact moving dim dimension tube left right
  let bound := max leftBound (max rightBound middleBound)
  have leftLe : leftBound ≤ bound := le_max_left ..
  have rightLe : rightBound ≤ bound := (le_max_left rightBound middleBound).trans (le_max_right ..)
  have middleLe : middleBound ≤ bound := (le_max_right rightBound middleBound).trans (le_max_right ..)
  obtain ⟨tolerance, tolPos, estimate⟩ := quotient bound loss (leftNonneg.trans leftLe) positive
  have density : FineCenters moving dim (fun rows force => DensityBounds param tolerance
      (roundSection moving rows) (volumeError param (roundSection moving rows) force)) := by
    refine ⟨tolerance, tolPos, ?_⟩
    rintro rows force ⟨_, _, _, _, _, _, _, error⟩
    simpa only [param, parameter, DensityBounds] using error
  have combined := (lower moving dim dimension tube cylinder).and (leftFine.and (rightFine.and
    (middleFine.and ((balance moving dim dimension tube).and density))))
  obtain ⟨cutoff, cutPos, atCenter⟩ := combined
  refine ⟨cutoff, cutPos, ?_⟩
  intro rows force ready sectionMap valueBound gradientBound frozenBounds axis unit logq label angle inside gate
  obtain ⟨jacLower, leftSlope, rightSlope, middleSlope, identityAt, errorAt⟩ := atCenter rows force ready
  let points := sectionSlice sectionMap
  let coord : Coords 6 := ![logq, label, angle, 0, 0, 0]
  let jac := chartLift (ratio param sectionMap)
  let frozen := chartLift (frozenForce dim sectionMap)
  let sampled := chartLift (sampledForce param sectionMap axis force)
  let err := volumeError param sectionMap force axis
  have slope : jetLength points param coord (coordinateDeriv jac coord) ≤ bound := by
    by_cases onLeft : logq ≤ left
    · exact (leftSlope logq onLeft label angle inside gate).trans leftLe
    by_cases onRight : right ≤ logq
    · exact (rightSlope logq onRight label angle inside gate).trans rightLe
    exact (middleSlope logq ⟨le_of_not_ge onLeft, le_of_not_ge onRight⟩ label angle inside gate).trans middleLe
  obtain ⟨valueEq, jetEq⟩ := identityAt axis unit logq label angle inside gate
  obtain ⟨_, errValue, errSquare⟩ := errorAt axis unit logq label angle inside gate.le
  obtain ⟨sampleValue, sampleSlope⟩ := estimate points param coord (jac coord) (err coord) (frozen coord)
    (sampled coord) (coordinateDeriv jac coord) (coordinateDeriv err coord) (coordinateDeriv frozen coord)
    (coordinateDeriv sampled coord) (jacLower logq label angle inside gate) slope errValue errSquare valueEq jetEq
  obtain ⟨frozenValue, frozenSlope⟩ := frozenBounds logq label angle inside gate
  exact ⟨sampleValue.trans (add_le_add frozenValue (le_refl loss)),
    sampleSlope.trans (add_le_add frozenSlope (le_refl loss))⟩

end Cartan.Glue
