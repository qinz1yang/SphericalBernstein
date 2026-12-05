import Cartan.Lib.SlabCenterTubeColumns

noncomputable section

open scoped InnerProductSpace

namespace Cartan.SlabCenterNormalJets

open SlabCenterTubeColumns FoldedContactGram

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

theorem contractions {points : Field (Vec 3)} {param time label : ℝ} (positive : 0 < param)
    (smooth : ContDiffAt ℝ 2 (Function.uncurry points) (time, label)) (frame : Frame points param time label) :
    let sl := measureSlice points param time label
    let speed := fun xx zz => (measureSlice points param xx zz).speed
    let rate := timeRate param time
    let clockX := deriv (fun arg => (timeRate param arg)⁻¹) time
    let normal := sliceNormal points time label
    let jet := secondAngular points time label
    rate ^ 2 * (⟪normal, jet 0 0⟫_ℝ - sl.speed * clockX) =
        rate * derivAxis 0 speed time label + sl.drift * derivAxis 1 speed time label + sl.curv 0 * (sl.drift * sl.length) ^ 2 ∧
    rate * ⟪normal, jet 0 1⟫_ℝ = derivAxis 1 speed time label + sl.curv 0 * sl.drift * sl.length ^ 2 ∧
    ⟪normal, jet 1 1⟫_ℝ = sl.curv 0 * sl.length ^ 2 ∧
    ⟪normal, jet 0 2⟫_ℝ = 0 ∧ ⟪normal, jet 1 2⟫_ℝ = 0 ∧ ⟪normal, jet 2 2⟫_ℝ = 0 := by
  let sl := measureSlice points param time label
  let speed := fun xx zz => (measureSlice points param xx zz).speed
  let rate := timeRate param time
  let normal := sliceNormal points time label
  let along := tangent points time label
  let point := points time label
  let px := derivAxis 0 points time label
  let nx := derivAxis 0 (sliceNormal points) time label
  let nz := derivAxis 1 (sliceNormal points) time label
  let speedX := derivAxis 0 speed time label
  let speedZ := derivAxis 1 speed time label
  let clockX := deriv (fun arg => (timeRate param arg)⁻¹) time
  let jet := secondAngular points time label
  have ratePos (xx : ℝ) : 0 < timeRate param xx := by unfold timeRate; positivity
  have rateNe : rate ≠ 0 := (ratePos time).ne'
  have lengthNe : sl.length ≠ 0 := frame.positive.ne'
  have normalAlong : ⟪normal, along⟫_ℝ = 0 := frame.normalTangent
  have normalPoint : ⟪normal, point⟫_ℝ = 0 := (real_inner_comm ..).trans frame.pointNormal
  have alongPoint : ⟪along, point⟫_ℝ = 0 := (real_inner_comm ..).trans frame.pointTangent
  have alongAlong : ⟪along, along⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, frame.tangentUnit]; norm_num
  have timeP : rate • px = sl.speed • normal + (sl.drift * sl.length) • along := frame.timePoint
  have timeN : rate • nx = (-sl.speed) • point + (- (speedZ / sl.length) - sl.curv 0 * sl.drift * sl.length) • along := frame.timeNormal
  have angleN : nz = (-sl.curv 0 * sl.length) • along := frame.angularNormal
  have dotX : rate ^ 2 * ⟪px, nx⟫_ℝ = -(sl.drift * speedZ + sl.curv 0 * (sl.drift * sl.length) ^ 2) := by
    calc
      _ = ⟪rate • px, rate • nx⟫_ℝ := by rw [real_inner_smul_left, real_inner_smul_right]; ring
      _ = _ := by
        rw [timeP, timeN]
        simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
          normalAlong, normalPoint, alongPoint, alongAlong, mul_zero, mul_one, zero_add, add_zero]
        field_simp [lengthNe]; ring
  have dotZ : rate * ⟪px, nz⟫_ℝ = -(sl.curv 0 * sl.drift * sl.length ^ 2) := by
    rw [← real_inner_smul_left, timeP, angleN]
    simp only [inner_add_left, real_inner_smul_left, real_inner_smul_right, normalAlong, alongAlong]; ring
  have pxDiff : DifferentiableAt ℝ (Function.uncurry (derivAxis 0 points)) (time, label) :=
    (CylinderInteriorPartialJets.axis_regular (order := 1) 0 smooth).differentiableAt one_ne_zero
  have rateDiff : DifferentiableAt ℝ (fun arg : ℝ × ℝ => timeRate param arg.1) (time, label) := by
    unfold timeRate; fun_prop (disch := positivity)
  have speedDiff : DifferentiableAt ℝ (Function.uncurry speed) (time, label) :=
    (rateDiff.smul pxDiff).inner ℝ frame.normalDiff
  have clockDiff : DifferentiableAt ℝ (fun arg => (timeRate param arg)⁻¹) time := by
    unfold timeRate; fun_prop (disch := positivity)
  have scaled (xx zz : ℝ) : (timeRate param xx)⁻¹ * speed xx zz =
      ⟪derivAxis 0 points xx zz, sliceNormal points xx zz⟫_ℝ := by
    change (timeRate param xx)⁻¹ * ⟪timeRate param xx • _, _⟫_ℝ = _
    rw [real_inner_smul_left, inv_mul_cancel_left₀ (ratePos xx).ne']
  have scalarX := (clockDiff.hasDerivAt.mul (time_line speedDiff)).unique
    (((time_line pxDiff).inner ℝ (time_line frame.normalDiff)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun value => scaled value label))
  change clockX * sl.speed + rate⁻¹ * speedX = ⟪px, nx⟫_ℝ + ⟪jet 0 0, normal⟫_ℝ at scalarX
  have scalarZ := ((label_line speedDiff).const_mul rate⁻¹).unique
    (((label_line pxDiff).inner ℝ (label_line frame.normalDiff)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun value => scaled time value))
  change rate⁻¹ * speedZ = ⟪px, nz⟫_ℝ + ⟪jet 0 1, normal⟫_ℝ at scalarZ
  change rate ^ 2 * (⟪normal, jet 0 0⟫_ℝ - sl.speed * clockX) = _ ∧ rate * ⟪normal, jet 0 1⟫_ℝ = _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change _ = rate * speedX + sl.drift * speedZ + sl.curv 0 * (sl.drift * sl.length) ^ 2
    calc
      _ = rate ^ 2 * (rate⁻¹ * speedX) - rate ^ 2 * ⟪px, nx⟫_ℝ := by
        rw [real_inner_comm (jet 0 0) normal]; linear_combination -(rate ^ 2) * scalarX
      _ = _ := by rw [dotX]; field_simp [rateNe]; ring
  · change _ = speedZ + sl.curv 0 * sl.drift * sl.length ^ 2
    calc
      _ = rate * (rate⁻¹ * speedZ) - rate * ⟪px, nz⟫_ℝ := by
        rw [real_inner_comm (jet 0 1) normal]; linear_combination -rate * scalarZ
      _ = _ := by rw [dotZ, mul_inv_cancel_left₀ rateNe]; ring
  · change ⟪normal, jet 1 1⟫_ℝ = (⟪jet 1 1, normal⟫_ℝ / sl.length ^ 2) * sl.length ^ 2
    rw [real_inner_comm normal, div_mul_cancel₀ _ (pow_ne_zero _ lengthNe)]
  · change ⟪normal, nx⟫_ℝ = 0
    apply (mul_eq_zero.mp (show rate * ⟪normal, nx⟫_ℝ = 0 by
      rw [← real_inner_smul_right, timeN, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        normalPoint, normalAlong]; ring)).resolve_left rateNe
  · change ⟪normal, nz⟫_ℝ = 0
    rw [angleN, real_inner_smul_right, normalAlong, mul_zero]
  · change ⟪normal, -point⟫_ℝ = 0
    rw [inner_neg_right, normalPoint, neg_zero]

end Cartan.SlabCenterNormalJets
