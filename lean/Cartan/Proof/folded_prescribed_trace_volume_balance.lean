import Cartan.Spec.folded_prescribed_trace_volume_balance
import Cartan.Lib.FoldedBracketingCoefficients
import Cartan.Lib.FoldedMeridianUndilation
import Cartan.Lib.FoldedSeedMeridian
import Cartan.Lib.FoldedTestPackedPath
import Cartan.Lib.SeedChamberGeometry

namespace Cartan.Proof

open Folded SharpContinuation FoldedAngularSpliceAssembly FoldedContactNormalVariation
open Set (Ioo)

private theorem traceVolumeAlgebra (radius stretch sampled base time : ℝ) :
    radius * stretch * ((1 - time) * sampled) =
      (1 - time) * (radius * (stretch * sampled - base) + radius * 1 * base) := by ring

private theorem traceVolumeErrorValue {dim : ℕ} (param : ℝ) (sectionMap : Field (Vec 4))
    (force : Vec (dim + 6) → ℝ) (axis : Vec dim) (logq label angle : ℝ) :
    volumeError param sectionMap force axis ![logq, label, angle, 0, 0, 0] =
      √(1 - (center param sectionMap logq label 2) ^ 2) *
        (ratio param sectionMap logq label angle * force (meridianPoint axis (sample param sectionMap logq label angle)) -
          FoldedAngularSpliceAssembly.trace dim param sectionMap logq label) := rfl

set_option maxHeartbeats 2000000 in
theorem folded_prescribed_trace_volume_balance : Cartan.Spec.folded_prescribed_trace_volume_balance := by
  intro moving dim dimension param tube rows sectionMap buffer force time map height solution axis axisUnit
    logq label labelInside
  have inLabels {angle : ℝ} (inside : angle ∈ Ioo (0 : ℝ) (Real.pi / 6)) : angle ∈ labels :=
    ⟨by linarith [inside.1, Real.pi_pos], inside.2.le⟩
  let beta := sectionBeta sectionMap logq label
  obtain ⟨radial, axialPos, axialSquare⟩ :=
    FoldedSquareInverse.sectionBeta_facts buffer logq (inLabels labelInside)
  have axial : sectionMap beta label 2 = FoldedPhysicalParallelCoordinates.timeAxis logq :=
    (sq_eq_sq₀ axialPos.le (FoldedTestPackedPath.axis_inside logq).1.le).mp
      (axialSquare.trans (FoldedPhysicalParallelCoordinates.timeAxis_sq logq).symm)
  have logCoordinate : Real.log (sectionMap beta label 2 / √(1 - (sectionMap beta label 2) ^ 2)) = logq := by
    change FoldedEndpointRadialWeights.logRadius (sectionMap beta label 2) = logq
    rw [axial, FoldedTestPackedPath.log_axis]
  let point := sample param sectionMap logq label (height logq label)
  have sampleEq : physicalAngularGraph param sectionMap height beta label = point := by
    dsimp only [physicalAngularGraph, point, sample, FoldedAngularSpliceAssembly.center]
    rw [logCoordinate] <;> rfl
  have prescribed : graphTrace dim sectionMap height logq label = (1 - time) * force (meridianPoint axis point) := by
    exact (solution.trace beta label ⟨radial, labelInside⟩ axis axisUnit).trans
      (congrArg (fun samplePoint => (1 - time) * force (meridianPoint axis samplePoint)) sampleEq)
  have positive : 0 < param := (FoldedBracketingCoefficients.parameters dimension).1
  have agree (source angle : ℝ) (inside : interior source angle) :
      physicalAngularGraph param sectionMap 0 source angle = dilatedSection param sectionMap source angle :=
    FoldedSeedMeridian.zero_graph_eq positive buffer inside.1 (inLabels inside.2)
      (FoldedMeridianUndilation.roundSection_unit moving rows tube (inLabels inside.2))
  have zeroTrace : graphTrace dim sectionMap 0 logq label = FoldedAngularSpliceAssembly.trace dim param sectionMap logq label :=
    congrArg PhysicalGeometry.trace (SeedChamberGeometry.geometry_eq agree dim (beta := beta) (label := label) ⟨radial, labelInside⟩)
  have zeroRatio : ratio param sectionMap logq label 0 = 1 := by simp [ratio]
  dsimp only [parallelWeight]
  rw [traceVolumeErrorValue, prescribed, zeroTrace, zeroRatio]
  exact traceVolumeAlgebra _ _ _ _ _

end Cartan.Proof
