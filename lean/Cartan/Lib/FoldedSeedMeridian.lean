import Cartan.Lib.FoldedEndpointRadialWeights
import Cartan.Lib.FoldedPhysicalCenterFrame

noncomputable section

open Set

namespace Cartan.FoldedSeedMeridian

open Folded FoldedCenterPreparation FoldedEndpointRadialWeights FoldedPhysicalParallelCoordinates

theorem recover_beta {sectionMap : Field (Vec 4)} (buffer : SectionBuffer sectionMap) {beta label : ℝ}
    (radial : beta ∈ Ioo (0 : ℝ) (Real.pi / 2)) (valid : label ∈ SharpContinuation.labels) :
    sectionBeta sectionMap (logRadius (sectionMap beta label 2)) label = beta := by
  let entry := sectionMap beta label 2
  have inside : entry ∈ Ioo (0 : ℝ) 1 := source_entry buffer radial valid
  have rad : 0 < 1 - entry ^ 2 := (entries (param := 1) one_pos inside).1
  have pos := div_pos inside.1 (Real.sqrt_pos.mpr rad)
  apply FoldedMeridianSampling.select_beta buffer valid (Ioo_subset_Icc_self radial)
  change entry ^ 2 = FoldedSlice.targetLevel (logRadius entry)
  rw [FoldedSlice.targetLevel, logRadius, two_mul, Real.exp_add, Real.exp_log pos, ← sq,
    div_pow, Real.sq_sqrt rad.le]
  field_simp [rad.ne']
  ring

theorem zero_graph_eq {sectionMap : Field (Vec 4)} {param beta label : ℝ} (positive : 0 < param)
    (buffer : SectionBuffer sectionMap) (radial : beta ∈ Ioo (0 : ℝ) (Real.pi / 2))
    (valid : label ∈ SharpContinuation.labels) (unit : ‖sectionMap beta label‖ = 1) :
    physicalAngularGraph param sectionMap 0 beta label = dilatedSection param sectionMap beta label := by
  let entry := sectionMap beta label 2
  have inside := source_entry buffer radial valid
  have bound : entry ^ 2 < 1 := sub_pos.mp (entries positive inside).1
  have inverse := recover_beta buffer radial valid
  have parallel : parallelSlice (sectionSlice sectionMap) (logRadius entry) label 0 =
      direction (FoldedSlice.nonaxial (sectionMap beta label)) := by
    simp only [parallelSlice, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero,
      sectionSlice, entry, inverse, FoldedSlice.nonaxial]
  have axialEq := dilated_coordinate positive sectionMap beta label unit bound
  dsimp only [logRadius, entry] at parallel
  simp only [physicalAngularGraph, Pi.zero_apply, parallel, axialEq]
  exact (FoldedPhysicalCenterFrame.dilate_as_pack positive sectionMap beta label unit bound).symm

end Cartan.FoldedSeedMeridian
