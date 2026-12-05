import Cartan.Spec.axial_rotated_link_normal_trace
import Cartan.Spec.axial_interior_product_patch
import Cartan.Spec.round_patch_transport_oriented_trace
import Cartan.Spec.axial_meridian_gram_formula
import Cartan.Spec.axial_meridian_normal_second_form
import Cartan.Spec.axial_meridian_rank_one_contraction
import Cartan.Spec.axial_orbit_trace_increment

namespace Cartan.Glue

open Cartan.Round Cartan.Axial Cartan.AxialTraceCharts

theorem axial_rotated_link_normal_trace :
    Cartan.Spec.axial_interior_product_patch →
    Cartan.Spec.round_patch_transport_oriented_trace →
    Cartan.Spec.axial_meridian_gram_formula →
    Cartan.Spec.axial_meridian_normal_second_form →
    Cartan.Spec.axial_meridian_rank_one_contraction →
    Cartan.Spec.axial_orbit_trace_increment →
    Cartan.Spec.axial_rotated_link_normal_trace := by
  intro charts transport gram normalForm contract orbit dim admissible surface normal reflected
  cases dim with
  | zero => omega
  | succ fiberDim =>
    dsimp only [InteriorLiftNormalTrace]
    intro point positive direction unitDirection source atSource target atTarget
    let scale := parameter (fiberDim + 1)
    let lifted := liftNormal scale (normal point) direction
    let meridian := meridianPatch scale source direction
    have fiberBound : (3 : ℝ) ≤ (fiberDim : ℝ) := by
      exact_mod_cast (show 3 ≤ fiberDim by omega)
    have scaleEq : scale = 3 / (fiberDim : ℝ) := by simp [scale, parameter]
    have scalePos : 0 < scale := by rw [scaleEq]; exact div_pos (by norm_num) (by linarith)
    have scaleLe : scale ≤ 1 := by rw [scaleEq]; exact (div_le_one (by linarith)).2 fiberBound
    have sourceNormal := reflected.2.1.2 point source atSource
    obtain ⟨fiber, atFiber, atProduct⟩ :=
      charts fiberDim admissible surface point positive.2 source atSource direction unitDirection
    have metricEq := gram (fiberDim + 1) scale scalePos scaleLe surface point source atSource
      direction unitDirection
    obtain ⟨fixedNormal, formEq⟩ := normalForm (fiberDim + 1) scale scalePos scaleLe surface point
      source atSource (normal point) sourceNormal direction unitDirection
    have fixedMean : mean meridian.chart meridian.base lifted =
        dilationLength scale (axial point) / normalLength scale (axial (normal point)) *
          (mean source.chart source.base (normal point) -
            (1 - scale) / (1 - (1 - scale) * axial (normal point) ^ 2) * bending source (normal point)) := by
      unfold mean shape
      rw [metricEq, formEq]
      exact contract scale scalePos scaleLe surface point source atSource (normal point) sourceNormal
    obtain ⟨productNormal, productMean⟩ := orbit fiberDim admissible surface point source atSource
      positive.2 direction fiber atFiber atProduct (normal point) fixedNormal
    obtain ⟨targetNormal, targetMean⟩ := transport _ _ _ _ _ target atProduct atTarget lifted productNormal
    refine ⟨targetNormal, ?_⟩
    change mean target.chart target.base lifted = dilationLength scale (axial point) *
      forceAt scale source (normal point) / normalLength scale (axial (normal point))
    rw [targetMean, productMean, fixedMean, forceAt, atSource.1]
    ring

end Cartan.Glue
