import Cartan.Lib.FoldedSlabRayCoordinates
import Cartan.Lib.FoldedGraphChamber

noncomputable section

namespace Cartan.FoldedSlabChartRayLaws

open Set FoldedSlabRayCoordinates FoldedCoreSlab
open scoped Matrix.Norms.Frobenius

theorem direction_norm (label : ℝ) (rotation : FoldedBindingDisk.Rotation) :
    ‖matrixDirection label rotation‖ = 1 := by
  change ‖frame.symm (conjugate rotation (FoldedGraphDiagonal.circle label))‖ = 1
  rw [frame.symm.norm_map, Polar.norm_polar_conjugate, FoldedGraphDiagonal.circle_norm]

theorem direction_presentation {matrix : Vec 5} (unit : ‖matrix‖ = 1) :
    ∃ label ∈ SharpContinuation.labels, ∃ rotation, matrix = matrixDirection label rotation := by
  have framed : ‖frame matrix‖ = 1 := (frame.norm_map _).trans unit
  obtain ⟨label, valid, rotation, equality⟩ := FoldedGraphChamber.unit_presentation _ framed
  refine ⟨label, valid, rotation, ?_⟩
  change matrix = frame.symm (conjugate rotation (FoldedGraphDiagonal.circle label))
  simpa only [LinearIsometryEquiv.symm_apply_apply] using congrArg frame.symm equality

theorem unit_source_mem {logq offset : ℝ} (radial : Real.exp logq ∈ Ioo (1 / 4) 13)
    (label : ℝ) (rotation : FoldedBindingDisk.Rotation) (small : |offset| < 1 / 2 ^ 22) :
    ((logq, matrixDirection label rotation), offset) ∈ domain := by
  exact ⟨⟨radial, norm_ne_zero_iff.mp (by rw [direction_norm]; norm_num)⟩, abs_lt.mp small⟩

theorem forward_unit {param sectionMap} (chart : Chart param sectionMap) {logq label offset : ℝ}
    (radial : Real.exp logq ∈ Ioo (1 / 4) 13) (valid : label ∈ SharpContinuation.labels)
    (small : |offset| < 1 / 2 ^ 22) (rotation : FoldedBindingDisk.Rotation) :
    chart.forward ((logq, matrixDirection label rotation), offset) =
      ray param sectionMap logq label offset rotation := by
  simpa only [one_smul] using
    (chart.ray_values logq radial label valid offset small rotation).2 1 zero_lt_one

theorem forward_coordinates {param sectionMap} (chart : Chart param sectionMap)
    (source : Source) (member : source ∈ domain) :
    (chart.forward source).1 = timeAt param source.1.1 ∧ ‖(chart.forward source).2‖ = ‖source.1.2‖ := by
  rcases source with ⟨⟨logq, matrix⟩, offset⟩
  obtain ⟨⟨radial, nonzero⟩, inside⟩ := member
  obtain ⟨label, valid, rotation, direction⟩ :=
    direction_presentation (NormedSpace.norm_normalize nonzero)
  have scaled : ‖matrix‖ • matrixDirection label rotation = matrix := by
    rw [← direction, NormedSpace.norm_smul_normalize]
  obtain ⟨unit, along⟩ := chart.ray_values logq radial label valid offset (abs_lt.mpr inside) rotation
  have value := along ‖matrix‖ (norm_pos_iff.mpr nonzero)
  rw [scaled] at value
  rw [value]
  exact ⟨rfl, by simp only [norm_smul, Real.norm_of_nonneg (norm_nonneg _), unit, mul_one]⟩

end Cartan.FoldedSlabChartRayLaws
