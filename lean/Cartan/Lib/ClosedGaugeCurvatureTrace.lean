import Cartan.Lib.ClosedGaugeProjectionJets
import Cartan.Lib.ClosedChartWeakBracket

noncomputable section

open Set InnerProductSpace
open scoped InnerProductSpace
open Cartan.PhysicalChordGauge Cartan.PhysicalDistanceBochnerForms Cartan.ChordHeatAreaCalculus
open Cartan.EuclidVar.Analysis.GeometricMeasure.Submanifold Cartan.ClosedChartGreenFormula
open Cartan.ClosedGaugeProjectionJets Cartan.ClosedChartWeakBracket

namespace Cartan.ClosedGaugeCurvatureTrace

variable {amb half : ℕ} {surface : Set (Vec amb)} {distance : Vec amb → ℝ} {point : Vec amb}

def opTrace (op : Vec amb →L[ℝ] Vec amb) := LinearMap.trace ℝ (Vec amb) op.toLinearMap

theorem trace_add (first last : Vec amb →L[ℝ] Vec amb) : opTrace (first + last) = opTrace first + opTrace last :=
  (LinearMap.trace ℝ (Vec amb)).map_add first.toLinearMap last.toLinearMap

theorem trace_swap (first last : Vec amb →L[ℝ] Vec amb) : opTrace (first ∘L last) = opTrace (last ∘L first) :=
  LinearMap.trace_comp_comm' last.toLinearMap first.toLinearMap

theorem curvature_trace (extn : Extension surface) (charts : ClosedCharts half surface) (mem : point ∈ surface)
    (reg : ContDiff ℝ 2 distance) :
    let slope := extn.slope distance point
    let jac := fderiv ℝ (extn.slope distance) point
    let proj := extn.proj point
    let jet := fderiv ℝ extn.proj point slope
    opTrace (jac ∘L jet) - opTrace ((jac ∘L jac) ∘L proj) - ⟪meanCurvatureT surface point, jac slope⟫_ℝ =
      -gaussRemainder surface distance 0 point := by
  let slope := extn.slope distance point
  let jac := fderiv ℝ (extn.slope distance) point
  let proj := extn.proj point
  let jet := fderiv ℝ extn.proj point slope
  let frame := tangentFrameT surface point
  let second := secondFundamentalFormT surface point
  let entry := fun first last : Vec amb => fderiv ℝ (fderiv ℝ distance) point first last + fderiv ℝ distance point (second first last)
  let mean := meanCurvatureT surface point
  have slopeTan : slope ∈ tangentSpaceT surface point := extn.slope_mem distance mem
  have tan (index) : frame index ∈ tangentSpaceT surface point := Subtype.coe_prop _
  have traceProj (op : Vec amb →L[ℝ] Vec amb) : opTrace (op ∘L proj) = ∑ index, ⟪frame index, op (frame index)⟫_ℝ := by
    dsimp only [proj, opTrace]; rw [extn.agrees mem]; exact trace_projected ..
  have sep : jac ∘L jet = ((jac ∘L jet) ∘L proj) + ((jac ∘L proj) ∘L jet) := by
    ext vec : 1
    change jac (jet vec) = jac (jet (proj vec)) + jac (proj (jet vec))
    rw [← map_add, add_comm, ← extn.jet_idem charts mem slopeTan vec]
  have shape (index) : jet (frame index) = second (frame index) slope :=
    (extn.jet_second charts mem slopeTan _).trans (((second_fundamental_form_coreT _ _ _ charts.2).1 _ mem _ slopeTan _ (tan index)).1)
  have decomposition (index) : jac (frame index) = proj (jac (frame index)) + jet (frame index) :=
    (shape index).symm ▸ extn.slope_jet_normal charts mem reg (tan index)
  have pair (first last) : ⟪jac (frame first), frame last⟫_ℝ = entry (frame first) (frame last) :=
    extn.slope_hessian charts mem reg (tan first) (tan last)
  have projected (index) : ⟪frame index, jac (proj (jac (frame index)))⟫_ℝ =
      ∑ last, entry (frame index) (frame last) ^ 2 := by
    dsimp only [proj]; rw [extn.agrees mem, tangentProjection_sum, map_sum, inner_sum]
    apply Finset.sum_congr rfl
    intro last _
    change ⟪frame index, jac (⟪frame last, jac (frame index)⟫_ℝ • frame last)⟫_ℝ = _
    rw [map_smul, real_inner_smul_right, real_inner_comm (jac (frame last)) (frame index), real_inner_comm (jac (frame index)) (frame last),
      extn.slope_symmetric charts mem reg (tan last) (tan index), pair, sq]
  have normPart (index) : ⟪frame index, jet (jac (frame index))⟫_ℝ = ‖second (frame index) slope‖ ^ 2 := by
    rw [← extn.jet_symmetric charts mem slopeTan]
    calc ⟪jet (frame index), jac (frame index)⟫_ℝ = ⟪jet (frame index), proj (jac (frame index)) + jet (frame index)⟫_ℝ :=
          congrArg (inner ℝ (jet (frame index))) (decomposition index)
      _ = _ := by
        rw [inner_add_right, shape, real_inner_self_eq_norm_sq,
          ((second_fundamental_form_coreT _ _ _ charts.2).1 _ mem _ (tan index) _ slopeTan).2 _ (extn.proj_mem _ mem), zero_add]
  have square (index) : ⟪frame index, jac (jac (frame index))⟫_ℝ =
      (∑ last, entry (frame index) (frame last) ^ 2) + ⟪frame index, jac (jet (frame index))⟫_ℝ := calc
    _ = ⟪frame index, jac (proj (jac (frame index)) + jet (frame index))⟫_ℝ :=
      congrArg (fun vec => inner ℝ (frame index) (jac vec)) (decomposition index)
    _ = _ := by rw [map_add, inner_add_right, projected]
  have meanPair : ⟪mean, jac slope⟫_ℝ = ⟪mean, second slope slope⟫_ℝ := by
    calc _ = ⟪mean, proj (jac slope) + second slope slope⟫_ℝ := congrArg (inner ℝ mean) (extn.slope_jet_normal charts mem reg slopeTan)
         _ = _ := by rw [inner_add_right, mean_normal charts mem _ (extn.proj_mem _ mem), zero_add]
  change opTrace (jac ∘L jet) - opTrace ((jac ∘L jac) ∘L proj) - ⟪mean, jac slope⟫_ℝ = _
  rw [sep, trace_add, trace_swap (jac ∘L proj) jet, show jet ∘L (jac ∘L proj) = (jet ∘L jac) ∘L proj from rfl,
    traceProj, traceProj, traceProj, meanPair]
  simp only [ContinuousLinearMap.comp_apply, normPart, square, Finset.sum_add_distrib]
  simp only [gaussRemainder, ← extn.slope_eq distance mem, zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero]
  change _ = -((∑ first, ∑ last, entry (frame first) (frame last) ^ 2) + ⟪mean, second slope slope⟫_ℝ - ∑ index, ‖second (frame index) slope‖ ^ 2)
  ring

end Cartan.ClosedGaugeCurvatureTrace
