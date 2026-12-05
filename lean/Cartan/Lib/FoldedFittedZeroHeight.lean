import Cartan.Lib.FittedTraceSourceCoordinates
import Cartan.Lib.FoldedFittedForceSampling
import Cartan.Lib.FoldedLogMeridianModel
import Cartan.Lib.FoldedPhysicalCenterFrame

noncomputable section

namespace Cartan.FoldedFittedZeroHeight

open Set Folded FoldedSlice FittedSquareLevels

theorem selected_level {data : MovingData} {param : ℝ} (tube : BufferedTube data param)
    (time label : ℝ) : (compactPoint data param (sourceBeta data param time label) label 2) ^ 2 =
      targetLevel time := by
  have root := squareRoot_spec tube (Ioo_subset_Ico_self (targetLevel_mem time)) label
  exact (compact_axial_sq data param label ⟨root.1.1.le, root.1.2⟩).trans root.2.1

theorem graph_on_interior {data : MovingData} {param beta label : ℝ} (positive : 0 < param)
    (tube : BufferedTube data param) (inside : interior beta label) :
    let fitted := roundSection data (fittedRows data param)
    physicalAngularGraph param fitted 0 beta label = dilatedSection param fitted beta label := by
  intro fitted
  obtain ⟨time, recovered⟩ := FittedTraceSourceCoordinates.recover tube inside
  have point : fitted beta label = compactPoint data param beta label := fitted_compact ..
  have square : (fitted beta label 2) ^ 2 = targetLevel time := by
    rw [point, ← recovered]
    exact selected_level tube time label
  have axialPos : 0 < fitted beta label 2 := by
    rw [point]
    exact (FittedTraceSourceCoordinates.point_data tube inside).1
  have unit : ‖fitted beta label‖ = 1 := by
    rw [point]
    exact FittedTraceSourceCoordinates.unit tube beta label
  have logEq := FoldedLogMeridianModel.log_of_level axialPos square
  have selected : sectionBeta fitted time label = beta :=
    (FoldedFittedForceSampling.fitted_beta data param time label).trans recovered
  have parallel : parallelSlice (sectionSlice fitted) (FoldedEndpointRadialWeights.logRadius
      (fitted beta label 2)) label 0 = direction (nonaxial (fitted beta label)) := by
    rw [logEq]
    simp only [parallelSlice, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero,
      sectionSlice, selected, nonaxial]
  have axisBound := square.trans_lt (targetLevel_mem time).2
  have axis := FoldedPhysicalParallelCoordinates.dilated_coordinate positive fitted beta label unit axisBound
  dsimp only [FoldedEndpointRadialWeights.logRadius] at parallel
  simp only [physicalAngularGraph, Pi.zero_apply, parallel, axis]
  exact (FoldedPhysicalCenterFrame.dilate_as_pack positive fitted beta label unit axisBound).symm

end Cartan.FoldedFittedZeroHeight
