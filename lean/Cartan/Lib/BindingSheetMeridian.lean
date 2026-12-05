import Cartan.Lib.BindingSheetFrameEstimates
import Cartan.Lib.BindingSheetRadiusHeight

noncomputable section

open Set Filter Metric Topology
open scoped ContDiff

namespace Cartan.BindingSheetMeridian

open Folded FoldedCenterPreparation FoldedBindingCollar SharpContinuation BindingPolarMetricModel
open BindingSheetFrameEstimates BindingSheetRadiusHeight

def error (param : ℝ) (sectionMap : Field (Vec 4)) (height : Field ℝ) (radial label : ℝ) : Vec 3 :=
  radial • (parallelSlice (sectionSlice sectionMap) (logAt param radial) label
    (polarHeight param height radial label) - reference label)

theorem model_jet {param sectionMap} (polar : PolarFrame param sectionMap) {field : Field ℝ}
    {radial label along across : ℝ} (positive : 0 < radial) (inside : radial ≤ polar.width)
    (valid : label ∈ Icc 0 (Real.pi/6)) (frame : FrameBounds polar radial label (field radial label))
    (timeDer : HasDerivAt (fun radius => field radius label) across radial)
    (labelDer : HasDerivAt (field radial) along label) (scaled : |radial * across| ≤ 2/120000)
    (angularBound : |along| ≤ 2/120000) :
    let sample := fun radius angle => radius • (angular polar (radius, angle, field radius angle) - reference angle)
    (∃ vel, HasDerivAt (fun radius => sample radius label) vel radial ∧ ‖vel‖ ≤ 1/32) ∧
      ∃ vel, HasDerivAt (sample radial) vel label ∧ ‖vel‖ ≤ radial/32 := by
  let site : Site := (radial, label, field radial label)
  let linear := fderiv ℝ (angular polar) site
  have diff := (angular_smooth polar (site := site) ⟨positive.le, inside⟩ valid).differentiableAt (by simp)
  obtain ⟨pointBound, radialBound, tangentBound, verticalBound⟩ := frame
  have timePath := diff.hasFDerivAt.comp_hasDerivAt (f := fun arg : ℝ => (arg,label,field arg label)) radial
    ((hasDerivAt_id' radial).prodMk ((hasDerivAt_const radial label).prodMk timeDer))
  have labelPath := diff.hasFDerivAt.comp_hasDerivAt (f := fun arg : ℝ => (radial,arg,field radial arg)) label
    ((hasDerivAt_const label radial).prodMk ((hasDerivAt_id' label).prodMk labelDer))
  have timeJet := (hasDerivAt_id' radial).smul (timePath.sub (hasDerivAt_const radial (reference label)))
  have labelJet := (labelPath.sub (reference_deriv label)).const_smul radial
  constructor
  · refine ⟨_, timeJet, ?_⟩
    change ‖radial • (linear (1, 0, across) - 0) + (1:ℝ) • (angular polar site - reference label)‖ ≤ _
    have vector : radial • ((1:ℝ), (0:ℝ), across) = (radial, 0, 0) + (radial * across) • ((0:ℝ),0,(1:ℝ)) := by
      ext <;> simp
    rw [sub_zero, one_smul, ← map_smul, vector, map_add, map_smul]
    have amp := mul_le_mul scaled verticalBound.le (norm_nonneg (linear (0,0,1))) (by norm_num)
    exact (norm_add_le ..).trans (by
      have parts := norm_add_le (linear (radial,0,0)) ((radial*across) • linear (0,0,1))
      rw [norm_smul, Real.norm_eq_abs] at parts
      linarith only [pointBound, radialBound, parts, amp])
  · refine ⟨_, labelJet, ?_⟩
    change ‖radial • (linear (0,1,along) - tangent label)‖ ≤ _
    have vector : ((0:ℝ),(1:ℝ),along) = (0,1,0) + along • ((0:ℝ),0,(1:ℝ)) := by ext <;> simp
    rw [vector, map_add, map_smul, add_sub_right_comm, norm_smul, Real.norm_eq_abs, abs_of_pos positive]
    have parts := norm_add_le (linear (0,1,0)-tangent label) (along • linear (0,0,1))
    rw [norm_smul, Real.norm_eq_abs] at parts
    have amp := mul_le_mul angularBound verticalBound.le (norm_nonneg (linear (0,0,1))) (by norm_num)
    rw [div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ positive.le
    linarith only [parts, tangentBound, amp]

set_option maxHeartbeats 800000 in
theorem positive_jets {moving : MovingData} {param : ℝ} (positive : 0 < param)
    (tube : BufferedTube moving param) {rows : BandRows} (caps : SmoothCapRows (fittedRows moving param) rows)
    (buffer : SectionBuffer (roundSection moving rows)) :
    ∃ width > (0 : ℝ), width ≤ 1/2 ∧ ∀ height : Field ℝ, ChamberSmooth height →
      ClosedJet param (roundSection moving rows) height → ∀ radial ∈ Ioo 0 width,
      ∀ label ∈ Ioo 0 (Real.pi/6),
      let err := error param (roundSection moving rows) height
      (∃ vel, HasDerivAt (fun radius => err radius label) vel radial ∧ ‖vel‖ ≤ 1/32) ∧
        ∃ vel, HasDerivAt (err radial) vel label ∧ ‖vel‖ ≤ radial/32 := by
  obtain ⟨polar⟩ := Proof.cartan_folded_binding_polar_meridian moving param positive tube rows caps buffer
  obtain ⟨first, firstPos, half, jets⟩ := BindingSheetRadiusHeight.collar positive tube caps buffer
  obtain ⟨second, secondPos, widthLe, frame⟩ := BindingSheetFrameEstimates.collar polar
  let width := min first second
  have widthPos : 0 < width := lt_min firstPos secondPos
  have widthHalf := (min_le_left first second).trans half
  refine ⟨width, widthPos, widthHalf, ?_⟩
  intro height smooth gate radial inside label valid
  let field := polarHeight param height
  let sample := fun radius angle => radius • (angular polar (radius,angle,field radius angle) - reference angle)
  let realError := error param (roundSection moving rows) height
  have same {radius angle : ℝ} (good : radius ∈ Ioo 0 width) (angleMem : angle ∈ Icc 0 (Real.pi/6)) :
      realError radius angle = sample radius angle := by
    have hr : radius ∈ Ioo 0 1 := ⟨good.1, by linarith only [good.2, widthHalf]⟩
    have recover := radius_logAt positive hr
    have short : radiusAt param (logAt param radius) < polar.width := by
      rw [recover]; exact good.2.trans_le ((min_le_right ..).trans widthLe)
    have eqn := BindingLevelPolarRayLimits.model_closed positive tube (fun band => (caps band).1) buffer polar
      short (field radius angle) angleMem
    change parallelSlice _ _ _ _ = angular polar (radiusAt param (logAt param radius), angle, field radius angle) at eqn
    rw [recover] at eqn
    exact congrArg (fun val => radius • (val - reference angle)) eqn
  obtain ⟨shortFirst, shortSecond⟩ := lt_min_iff.mp inside.2
  obtain ⟨timeDer, labelDer, timeLe, labelLe⟩ := jets height smooth gate radial ⟨inside.1, shortFirst⟩ label valid
  have signed : label ∈ labels := ⟨by linarith [valid.1, Real.pi_pos], valid.2.le⟩
  have small := gate.1 (logAt param radial) label signed
  have fr := frame radial ⟨inside.1.le, shortSecond.le⟩ label (Ioo_subset_Icc_self valid) _ small
  obtain ⟨⟨firstVel, firstDer, firstLe⟩, secondVel, secondDer, secondLe⟩ := model_jet polar (field := field) inside.1
    (shortSecond.le.trans widthLe) (Ioo_subset_Icc_self valid) fr timeDer labelDer timeLe labelLe
  exact ⟨⟨firstVel, firstDer.congr_of_eventuallyEq (eventually_of_mem (isOpen_Ioo.mem_nhds inside) fun radius good =>
    same good (Ioo_subset_Icc_self valid)), firstLe⟩, secondVel,
    secondDer.congr_of_eventuallyEq (eventually_of_mem (isOpen_Ioo.mem_nhds valid) fun angle good =>
      same inside (Ioo_subset_Icc_self good)), secondLe⟩

end Cartan.BindingSheetMeridian
