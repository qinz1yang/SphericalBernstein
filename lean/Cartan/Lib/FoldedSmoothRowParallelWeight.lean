import Cartan.Lib.FoldedContactNormalVariation
import Cartan.Lib.FoldedMeridianSourceOrientation
import Cartan.Lib.FoldedParallelVelocityCross
import Cartan.Lib.FoldedContactFiber
import Cartan.Lib.FoldedEndpointMeridianRank
import Cartan.Lib.FoldedGraphWindowCalibration
import Cartan.Lib.CylinderTailWeight

noncomputable section

open Function Set Filter Topology
open scoped ContDiff InnerProductSpace

namespace Cartan.FoldedSmoothRowParallelWeight

open Folded FoldedCenterPreparation FoldedAngularSpliceAssembly FoldedContactNormalVariation
open FoldedLogMeridianModel FoldedLogMeridianWeights FoldedLogGraphContactGram FoldedAngularSpeedCofactor

private theorem signed_sample_data {moving : MovingData} {param : ℝ} (hp : 0 < param)
    (tube : BufferedTube moving param) {rows : BandRows} (buffer : SectionBuffer (roundSection moving rows))
    (time label : ℝ) (valid : label ∈ SharpContinuation.labels) (angle : ℝ) :
    let sectionMap := roundSection moving rows
    let pts := sectionSlice sectionMap
    √(1 - (center param sectionMap time label 2)^2) = radius param time ∧
    deriv (sample param sectionMap time label) angle = FoldedLogMeridianModel.insert
      (radius param time • deriv (parallelSlice pts time label) angle, 0) := by
  intro sectionMap pts
  have pole : center param sectionMap time label 2 = axis param time :=
    (congrArg (fun point : Vec 4 => point 2) (model_eq_sample hp tube buffer 0 time valid).2).symm
  have rad : √(1 - (center param sectionMap time label 2)^2) = radius param time := by
    rw [pole,show 1 - (axis param time)^2 = (radius param time)^2 by linarith only [unit_weights hp time],
      Real.sqrt_sq (radius_pos hp time).le]
  have func : sample param sectionMap time label = fun value => FoldedLogMeridianModel.insert
      (radius param time • parallelSlice pts time label value,axis param time) := by
    funext value
    rw [← rad,← pole]; rfl
  refine ⟨rad,?_⟩
  rw [func]
  have da := (FoldedParallelVelocityCross.angle_derivative pts time label angle).differentiableAt.hasDerivAt
  exact (FoldedLogMeridianModel.insert.hasFDerivAt.comp_hasDerivAt angle
    ((da.const_smul (radius param time)).prodMk (hasDerivAt_const angle (axis param time)))).deriv

private theorem signed_lift_diff {param : ℝ} (hp : 0 < param) {angular : Field (Vec 3)} {time label : ℝ}
    (diff : DifferentiableAt ℝ (uncurry angular) (time,label)) :
    DifferentiableAt ℝ (uncurry (lift param angular)) (time,label) := by
  have radiusD := (radius_derivative hp time).differentiableAt.comp (f := Prod.fst) (time,label) differentiableAt_fst
  have poleD := (axis_derivative hp time).differentiableAt.comp (f := Prod.fst) (time,label) differentiableAt_fst
  exact FoldedLogMeridianModel.insert.differentiableAt.comp (time,label) ((radiusD.smul diff).prodMk poleD)

set_option maxHeartbeats 8000000 in
theorem signed_density_eq_weight {moving : MovingData} {param : ℝ} (hp : 0 < param)
    (tube : BufferedTube moving param) {rows : BandRows} (regular : ∀ band, ContDiff ℝ ∞ (rows band))
    (buffer : SectionBuffer (roundSection moving rows)) (time label : ℝ) (inside : label ∈ Ioo 0 (Real.pi / 6))
    (height : Field ℝ) (smooth : SharpContinuation.ChamberSmooth height) (bound : |height time label| ≤ 1 / 2 ^ 23) :
    let sectionMap := roundSection moving rows
    signedSpeedDensity param sectionMap height time label = parallelWeight param sectionMap time label (height time label) := by
  intro sectionMap
  have valid : label ∈ SharpContinuation.labels := ⟨by linarith only [Real.pi_pos,inside.1],inside.2.le⟩
  let pts := sectionSlice sectionMap
  let sl := measureSlice pts param time label
  let rad := radius param time
  let pole := axis param time
  let rate := timeRate param time
  let mass := timeWeight param time / rate
  let baseGaps := ∏ index : Fin 3, sliceGap (pts time label) index
  have hood : univ ×ˢ Ioo (0 : ℝ) (Real.pi / 6) ∈ 𝓝 (time,label) :=
    (isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial,inside⟩
  have ps : ContDiffAt ℝ ∞ (uncurry pts) (time,label) := (FoldedEndpointAngularFrame.log_slice tube regular buffer time valid).1
  have ns : ContDiffAt ℝ ∞ (uncurry (sliceNormal pts)) (time,label) := (FoldedEndpointAngularFrame.log_normal tube regular buffer time valid).1
  have unitCurve : ∀ᶠ arg in 𝓝 label, ‖pts time arg‖ = 1 := by
    filter_upwards [Ioo_mem_nhds inside.1 inside.2] with arg member
    exact FoldedInteriorAngularChart.slice_unit moving tube rows buffer time arg member
  have nz : deriv (pts time) label ≠ 0 := FoldedEndpointAngularFrame.log_immersed buffer time valid
  have len : 0 < sl.length := norm_pos_iff.mpr nz
  obtain ⟨lower,lowerPos,estimate⟩ := FoldedInteriorAngularChart.stretch_at_time buffer
  have gapPos (index : Fin 3) : 0 < sliceGap (pts time label) index := by
    have positive := (mul_pos lowerPos (FoldedBufferedVolumeRatio.source_gap_positive inside index)).trans_le
      ((estimate time label 0 valid (by norm_num)).2 index)
    simpa only [parallelSlice,Real.cos_zero,Real.sin_zero,one_smul,zero_smul,add_zero] using positive
  have basePos : 0 < baseGaps := Finset.prod_pos (fun index _ => gapPos index)
  have cosPos : 0 < Real.cos (3 * label) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith only [Real.pi_pos,inside.1],by linarith only [inside.2]⟩
  have massPos : 0 < mass := div_pos (CylinderTailWeight.weight_pos hp.le time) (rate_pos hp time)
  have refEq : mass * Real.cos (3 * label) * sl.jac = mass * (sl.length * baseGaps) := by
    change mass * Real.cos (3 * label) * ((sl.length * baseGaps) / Real.cos (3 * label)) = _
    field_simp [cosPos.ne']
  let angle := height time label
  let angular := ray pts height
  let speed := deriv (parallelSlice pts time label) angle
  let width := (Real.cos angle - sl.curv 0 * Real.sin angle) * sl.length
  let others := ∏ index : Fin 3, FoldedContactFiber.stretch (sl.curv index.succ) angle
  let area := Real.sqrt (gram param time (derivAxis 0 angular time label) (derivAxis 1 angular time label))
  let field := model param sectionMap height
  let vel := deriv (sample param sectionMap time label) angle
  let normal := compactNormal (physicalAngularGraph param sectionMap height) (sectionBeta sectionMap time label) label
  have hs := smooth.contDiffAt hood
  have inStrip : (time,label) ∈ FoldedGraphWindowCalibration.strip := ⟨trivial,inside⟩
  have angularData := FoldedGraphWindowCalibration.angular_data tube regular buffer smooth inStrip
  have diff : DifferentiableAt ℝ (uncurry angular) (time,label) := angularData.1.differentiableAt (by simp)
  have unit : ∀ᶠ arg in 𝓝 (time,label), ‖uncurry angular arg‖ = 1 := angularData.2
  have crossEq : crossVec (derivAxis 1 angular time label) speed = width • angular time label :=
    FoldedParallelVelocityCross.graph_cross ps ns (hs.differentiableAt (by simp)) unitCurve nz param
  obtain ⟨radEq,velEq⟩ := signed_sample_data hp tube buffer time label valid angle
  have pairEq : ⟪vel,blade field time label⟫_ℝ = -(pole * rad^3 * width) := by
    change ⟪deriv (sample param sectionMap time label) angle,_⟫_ℝ = _
    rw [velEq]
    exact lift_pairing hp diff unit speed width crossEq
  have normEq : ‖blade field time label‖ = rad^2 * pole * area := lift_norm hp diff unit
  have normalEq : normal = -direction (blade field time label) :=
    FoldedMeridianSourceOrientation.model_normal hp tube regular buffer height time label inside (signed_lift_diff hp diff)
  have speedEq : ⟪vel,normal⟫_ℝ = (pole * rad^3 * width) / (rad^2 * pole * area) := by
    rw [normalEq,direction,inner_neg_right,real_inner_smul_right,pairEq,normEq]; ring
  have dx := ray_axis ps ns (hs.differentiableAt (by simp)) 0
  have dz := ray_axis ps ns (hs.differentiableAt (by simp)) 1
  have densityEq : contactDensity pts param time label angle (derivAxis 0 height time label) (derivAxis 1 height time label) =
      mass * area * (baseGaps * others) := by
    have product := FoldedContactFiber.parallel_gap_product (param := param) (fun index => (gapPos index).ne') angle
    change (mass * _ * ∏ index : Fin 3, sliceGap (parallelSlice pts time label angle) index) = _
    rw [product]
    dsimp only [area,gram,angular]
    rw [dx,dz]; rfl
  have ratioEq : ratio param sectionMap time label angle = (Real.cos angle - sl.curv 0 * Real.sin angle) * others :=
    Fin.prod_univ_succ _
  have wider : |height time label| ≤ 1 / 2^18 := bound.trans (by norm_num)
  have immersed : derivAxis 1 angular time label ≠ 0 :=
    FoldedEndpointMeridianRank.cylinder_angular_ne tube regular buffer inside smooth wider
  have areaPos : 0 < area := by
    let vx := timeRate param time • derivAxis 0 angular time label
    let vz := derivAxis 1 angular time label
    have schwarz := real_inner_mul_inner_self_le vx vz
    simp only [real_inner_self_eq_norm_sq] at schwarz
    apply Real.sqrt_pos.mpr
    change 0 < (1 + ‖vx‖^2) * ‖vz‖^2 - ⟪vx,vz⟫_ℝ^2
    nlinarith only [schwarz,sq_pos_of_pos (norm_pos_iff.mpr (show vz ≠ 0 from immersed))]
  change contactDensity pts param time label angle _ _ / (mass * Real.cos (3 * label) * sl.jac) * ⟪vel,normal⟫_ℝ =
    √(1 - (center param sectionMap time label 2)^2) * ratio param sectionMap time label angle
  rw [densityEq,refEq,speedEq,radEq,ratioEq]
  change mass * area * (baseGaps * others) / (mass * (sl.length * baseGaps)) *
    (pole * rad^3 * ((Real.cos angle - sl.curv 0 * Real.sin angle) * sl.length) / (rad^2 * pole * area)) = _
  have hr : rad ≠ 0 := (radius_pos hp time).ne'
  have hb : pole ≠ 0 := (axis_pos hp time).ne'
  field_simp [massPos.ne',areaPos.ne',basePos.ne',len.ne',hr,hb] <;> ring

end Cartan.FoldedSmoothRowParallelWeight
