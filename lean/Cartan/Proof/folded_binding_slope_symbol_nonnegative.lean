import Cartan.Spec.folded_binding_slope_symbol_nonnegative
import Cartan.Lib.FoldedBarrierFittedRegularity
import Cartan.Lib.FoldedBufferedVolumeRatio
import Cartan.Lib.FoldedSlopeGramConvex

noncomputable section

namespace Cartan.Proof

open Set Filter Folded FoldedCenterPreparation FoldedBindingContactGerms FoldedSlopeGramConvex
open scoped Topology

private theorem divided_slope_convex_interior {sectionMap : Field (Vec 4)}
    (buffer : SectionBuffer sectionMap) {param logq label value : ℝ} (positive : 0 < param)
    (inside : label ∈ Ioo 0 wall) (heightBound : |value| ≤ 1 / 2 ^ 18) :
    ConvexOn ℝ univ (fun slope : ℝ × ℝ =>
      dividedDensity (sectionSlice sectionMap) param ((logq, label), value, slope)) := by
  let points := sectionSlice sectionMap
  let surface := fun time angle => parallelSlice points time angle value
  let gaps := ∏ index : Fin 3, sliceGap (surface logq label) index
  let weight := timeWeight param logq / timeRate param logq * gaps / (wall - label)
  have bounds : label ∈ Icc (-wall) wall :=
    ⟨by linarith [inside.1, FoldedBarrierFittedRegularity.positive_wall], inside.2.le⟩
  obtain ⟨lower, lowerPos, stretches⟩ := FoldedInteriorAngularChart.stretch_at_time buffer
  have gapsPos : 0 < gaps := by
    apply Finset.prod_pos
    intro index _
    exact (mul_pos lowerPos (FoldedBufferedVolumeRatio.source_gap_positive inside index)).trans_le
      ((stretches logq label value bounds heightBound).2 index)
  have weightPos : 0 < weight := div_pos
    (mul_pos (FoldedBarrierFittedRegularity.weight_pos positive logq) gapsPos) (sub_pos.mpr inside.2)
  let area := slopeArea (derivAxis 0 surface logq label) (derivAxis 1 surface logq label)
    (deriv (parallelSlice points logq label) value) (timeRate param logq)
  have formula (slope : ℝ × ℝ) : dividedDensity points param ((logq, label), value, slope) =
      weight • area slope := by
    simp only [dividedDensity, divideWall, ite_eq_right inside.2.ne]
    change timeWeight param logq / timeRate param logq * area slope * gaps / (wall - label) =
      weight * area slope
    dsimp only [weight]
    ring
  change ConvexOn ℝ univ (fun slope => dividedDensity points param ((logq, label), value, slope))
  simp only [formula]
  exact (gram_slope_convex _ _ _ _).smul weightPos.le

theorem folded_binding_slope_symbol_nonnegative : Cartan.Spec.folded_binding_slope_symbol_nonnegative := by
  intro moving param rows positive _tube _cap buffer logq label value inside heightBound
  let points := sectionSlice (roundSection moving rows)
  change RegularAt points param logq label value → NonnegativeSlopeHessianAt points param logq label value
  intro regular
  let density := fun angle (slope : ℝ × ℝ) =>
    dividedDensity points param ((logq, angle), value, slope)
  have : (𝓝[Ioo (0 : ℝ) wall] label).NeBot :=
    FoldedBarrierFittedRegularity.label_limit ⟨inside.1.le, inside.2⟩
  have limit (slope : ℝ × ℝ) : Tendsto (fun angle => density angle slope)
      (𝓝[Ioo (0 : ℝ) wall] label) (𝓝 (density label slope)) := by
    have line : Continuous (fun angle : ℝ => ((logq, angle), value, slope)) := by fun_prop
    exact ((regular.1 slope).continuousAt.tendsto.comp (line.tendsto label)).mono_left nhdsWithin_le_nhds
  have convex : ConvexOn ℝ univ (density label) := by
    refine ⟨convex_univ, ?_⟩
    intro left _ right _ first second firstNonneg secondNonneg total
    apply le_of_tendsto_of_tendsto (limit (first • left + second • right))
      ((tendsto_const_nhds.mul (limit left)).add (tendsto_const_nhds.mul (limit right)))
    filter_upwards [self_mem_nhdsWithin] with angle inAngle
    exact (divided_slope_convex_interior buffer (logq := logq) positive inAngle heightBound.le).2
      (mem_univ left) (mem_univ right) firstNonneg secondNonneg total
  intro slope velocity
  let path := AffineMap.lineMap (k := ℝ) slope (velocity + slope)
  have path_eq (step : ℝ) : path step = slope + step • velocity := by
    simp [path, AffineMap.lineMap_apply_module', add_comm]
  have lineConvex : ConvexOn ℝ univ (fun step : ℝ => density label (slope + step • velocity)) := by
    simpa only [preimage_univ, Function.comp_def, path_eq] using convex.comp_affineMap path
  have lineDiff (step : ℝ) : DifferentiableAt ℝ (fun arg : ℝ => density label (slope + arg • velocity)) step := by
    exact ((regular.1 (slope + step • velocity)).differentiableAt (by norm_num)).comp step
      (show DifferentiableAt ℝ (fun arg : ℝ => ((logq, label), value, slope + arg • velocity)) step by fun_prop)
  exact (monotoneOn_univ.mp (lineConvex.monotoneOn_deriv (fun step _ => lineDiff step))).deriv_nonneg

end Cartan.Proof
