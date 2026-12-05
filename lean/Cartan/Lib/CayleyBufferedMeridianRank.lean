import Cartan.Lib.CayleyMeridianHessianReadout
import Cartan.Lib.FoldedPrescribedCayleyChart
import Cartan.Lib.SlabCenterTubeColumns
import Cartan.Lib.FoldedCapRowCurvatureControl
import Cartan.Lib.FoldedSignedTraceRegularFrame

noncomputable section

open Set Filter Topology Matrix
open scoped InnerProductSpace Matrix.Norms.Frobenius

namespace Cartan.CayleyBufferedMeridianRank

open Folded FoldedContactGram FoldedInvariantTubeJetMetric CayleyMeridianHessianReadout
open BindingCayleyColumns SlabCenterTubeColumns FoldedBarrierFittedRegularity
open FoldedBarrierRawEuler (wall)

theorem rank {sectionMap : Field (Vec 4)} {param : ℝ} {pos : Triple} (positive : 0 < param)
    (buffer : FoldedCenterPreparation.SectionBuffer sectionMap) (valid : pos 1 ∈ Icc 0 wall)
    (small : |pos 2| ≤ 1 / 2 ^ 18) (frame : Frame (sectionSlice sectionMap) param (pos 0) (pos 1)) :
    let metric := tubeMetric (sectionSlice sectionMap) param (full pos)
    IsUnit (block metric).det ∧ (∀ row col : Fin 3, metric (row.castAdd 3) (col.natAdd 3) = 0) ∧
      (pos 1 ∈ Ioo 0 wall → IsUnit metric.det) := by
  let pts := sectionSlice sectionMap
  let cols := columns pts (pos 0,pos 1,pos 2)
  have active := active_velocity frame (pos 2)
  have blocks := metric_blocks (pos := pos) (param := param) active
  obtain ⟨bound,hb,stretch⟩ := FoldedInteriorAngularChart.stretch_at_time buffer
  have estimates := stretch (pos 0) (pos 1) (pos 2) (chamber_mem valid) small
  have colOne : deriv (fun arg => parallelSlice pts (pos 0) arg (pos 2)) (pos 1) = cols 1 :=
    (((label_line frame.positionDiff).const_smul (Real.cos (pos 2))).add
      ((label_line frame.normalDiff).const_smul (Real.sin (pos 2)))).deriv
  have nz : cols 1 ≠ 0 := colOne ▸ norm_pos_iff.mp (hb.trans_le estimates.1)
  have orth : ⟪cols 1,cols 2⟫_ℝ = 0 := by
    rw [← colOne,(CoreSlabMeridianRates.angular_derivative frame (pos 2)).deriv,real_inner_smul_left]
    change _ * ⟪tangent pts (pos 0) (pos 1),ray pts (pos 0) (pos 1) (pos 2)⟫_ℝ = 0
    rw [real_inner_comm]; simp [ray,inner_add_left,real_inner_smul_left,frame.pointTangent,frame.normalTangent,pts]
  have size : ‖cols 2‖ ^ 2 = 1 := by
    change ‖(-Real.sin (pos 2)) • pts (pos 0) (pos 1) + Real.cos (pos 2) • sliceNormal pts (pos 0) (pos 1)‖ ^ 2 = 1
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, frame.pointNormal,
      norm_smul, norm_smul, frame.pointUnit, frame.normalUnit]
    simp [Real.norm_eq_abs,sq_abs]
  have independent := FoldedTubeHeightMeridian.independent_of_perp nz orth size
  have rate : timeRate param (pos 0) ≠ 0 := by unfold timeRate; positivity
  refine ⟨?_,blocks.2,?_⟩
  · rw [blocks.1]
    exact isUnit_iff_ne_zero.mpr (gram_positive rate independent).det_pos.ne'
  · intro inside
    have gaps (idx : Fin 3) : sliceGap (parallelSlice pts (pos 0) (pos 1) (pos 2)) idx ≠ 0 :=
      ((mul_pos hb (FoldedBufferedVolumeRatio.source_gap_positive inside idx)).trans_le (estimates.2 idx)).ne'
    apply isUnit_iff_ne_zero.mpr
    apply ne_of_gt
    apply Matrix.PosDef.det_pos
    apply FoldedTubeHeightPairing.metric_posDef_of_kernel rate
    exact FoldedTubeCayleyGapColumns.kernel_of_columns (active 1) (active 2)
      (FoldedTubeCayleyGapColumns.orbit_velocity_eq pts (pos 0) (pos 1) (pos 2)) gaps independent

theorem fitted_rank {moving : MovingData} {param : ℝ} {pos : Triple} (positive : 0 < param)
    (tube : BufferedTube moving param) (valid : pos 1 ∈ Icc 0 wall) (small : |pos 2| ≤ 1 / 2 ^ 18) :
    let metric := tubeMetric (angularSlice moving param) param (full pos)
    IsUnit (block metric).det ∧ (∀ row col : Fin 3, metric (row.castAdd 3) (col.natAdd 3) = 0) ∧
      (pos 1 ∈ Ioo 0 wall → IsUnit metric.det) := by
  have buffer := FoldedCapRowCurvatureControl.fitted_section_buffer tube
  have chart := Proof.folded_square_reference_chart moving param tube buffer.radial
  have frame := FoldedContactRegularFrame.of_regular param (FoldedFittedCenterHessian.fitted_smooth tube (pos 0,pos 1))
    (Eventually.of_forall (FoldedHessianMeridianCharts.fitted_unit moving tube))
    (norm_pos_iff.mp (FoldedHessianMeridianCharts.fitted_length (site := (pos 0,pos 1)) chart (chamber_mem valid)))
  rw [← FoldedFittedCenterHessian.fitted_slice] at frame ⊢
  exact rank positive buffer valid small frame

end Cartan.CayleyBufferedMeridianRank
