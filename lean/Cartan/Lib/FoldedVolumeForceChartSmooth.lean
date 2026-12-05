import Cartan.Lib.FoldedTubeVolumeJets
import Cartan.Lib.FoldedTestPackedPath
import Cartan.Lib.PhysicalGraphPlacement

noncomputable section

open Set Filter Function Topology
open scoped ContDiff

namespace Cartan.FoldedVolumeForceChartSmooth

open Folded FoldedCenterPreparation FoldedAngularSpliceAssembly FoldedPrescribedCylinderPullback
open FoldedPhysicalParallelCoordinates FoldedSignedParallelCoordinates FoldedClosedVolumeRatio

attribute [local irreducible] roundSection sectionBeta sectionSlice physicalGeometry
set_option maxHeartbeats 1800000

theorem sample_and_ratio {moving : MovingData} {dim : ℕ} {param : ℝ} (positive : 0 < param)
    (tube : BufferedTube moving param) {rows : BandRows} (caps : SmoothCapRows (fittedRows moving param) rows)
    (buffer : SectionBuffer (roundSection moving rows)) {force : Vec (dim + 6) → ℝ}
    (smooth : ContDiff ℝ ∞ force) {axis : Vec dim} (unit : ‖axis‖ = 1)
    {coord : Coords 6} {angle : Coords 6 → ℝ} (angleSmooth : ContDiffAt ℝ ∞ angle coord)
    (inside : coord 1 ∈ Ioo (0 : ℝ) (Real.pi / 6)) (short : |angle coord| ≤ 1 / 2 ^ 18) :
    let sectionMap := roundSection moving rows
    let sampled := fun pos : Coords 6 => sampledForce param sectionMap axis force (pos 0) (pos 1) (angle pos)
    let jac := fun pos : Coords 6 => ratio param sectionMap (pos 0) (pos 1) (angle pos)
    ContDiffAt ℝ ∞ sampled coord ∧ ContDiffAt ℝ ∞ jac coord ∧ 0 < jac coord := by
  intro sectionMap sampled jac
  let pull := fun pos : Coords 6 => (timeAxis (pos 0), pos 1, angle pos)
  have pullSmooth : ContDiffAt ℝ ∞ pull coord :=
    (FoldedTestPackedPath.axis_smooth.contDiffAt.comp (f := fun pos : Coords 6 => pos 0) coord
      (by fun_prop)).prodMk ((by fun_prop : ContDiffAt ℝ ∞ (fun pos : Coords 6 => pos 1) coord).prodMk angleSmooth)
  have bound : (pull coord).1 ^ 2 < 1 := (timeAxis_sq (coord 0)).trans_lt (FoldedSquareInverse.logSquare_mem _).2
  have valid : coord 1 ∈ SharpContinuation.labels := ⟨by linarith only [inside.1, Real.pi_pos], inside.2.le⟩
  have nearLabel : ∀ᶠ pos in 𝓝 coord, pos 1 ∈ Ioo (0 : ℝ) (Real.pi / 6) :=
    (isOpen_Ioo.preimage (continuous_apply (1 : Fin 6))).mem_nhds inside
  let physical := fun pos : Coords 6 => sample param sectionMap (pos 0) (pos 1) (angle pos)
  have packed := FoldedTestPackedPath.packed_smooth positive tube caps buffer (p := pull coord) bound valid
  have sampleAgree : physical =ᶠ[𝓝 coord] FoldedAngularReflectionLaw.packedChart moving rows param ∘ pull := by
    filter_upwards [nearLabel] with pos label
    exact sample_packed positive moving tube rows buffer (pos 0) (pos 1) (angle pos) label
  have sampleSmooth : ContDiffAt ℝ ∞ physical coord :=
    (packed.comp (f := pull) coord pullSmooth).congr_of_eventuallyEq sampleAgree
  have axial : ContDiffAt ℝ ∞ (fun pos : Coords 6 => center param sectionMap (pos 0) (pos 1) 2) coord :=
    (contDiffAt_piLp 2).mp sampleSmooth 2
  have radiusPos : 0 < 1 - (center param sectionMap (coord 0) (coord 1) 2) ^ 2 := by
    rw [show 1 - (center param sectionMap (coord 0) (coord 1) 2) ^ 2 = _ from
      FoldedSpliceRadius.center_radius moving positive tube rows buffer (coord 0) (Ioo_subset_Icc_self inside)]
    positivity
  have radius := (contDiffAt_const.sub (axial.pow 2)).sqrt radiusPos.ne'
  have meridian := (PhysicalGraphPlacement.meridian axis unit).toContinuousLinearMap.contDiff.comp_contDiffAt coord sampleSmooth
  have closed := closedRatio_facts tube rows caps buffer (pos := pull coord) bound (Ioo_subset_Icc_self inside) short
  have agree : jac =ᶠ[𝓝 coord] closedRatio moving rows ∘ pull := by
    filter_upwards [nearLabel] with pos label
    exact (closedRatio_eq buffer param (pos 0) (pos 1) (angle pos) label).symm
  exact ⟨radius.mul (smooth.comp_contDiffAt coord meridian), (closed.2.comp coord pullSmooth).congr_of_eventuallyEq agree,
    agree.self_of_nhds.symm ▸ closed.1⟩

end Cartan.FoldedVolumeForceChartSmooth
