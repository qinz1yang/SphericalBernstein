import Cartan.Spec.folded_slab_fitted_time_meridian_form
import Cartan.Lib.FoldedFittedCenterHessian
import Cartan.Lib.SlabCenterMetricDifferential
import Cartan.Lib.SlabCenterNormalJets
import Cartan.Lib.SlabChristoffelGramRestriction

noncomputable section

open Matrix
open scoped InnerProductSpace Matrix.Norms.Frobenius

namespace Cartan.Proof

open BindingCayleyColumns FoldedContactGram FoldedFittedCenterHessian SlabCenterTubeColumns
open SlabCenterMetricDifferential SlabChristoffelGramRestriction

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem folded_slab_fitted_time_meridian_form : Cartan.Spec.folded_slab_fitted_time_meridian_form := by
  intro moving param positive tube cylinder time label inside points fiber temporal meridian
  let sl := measureSlice points param time label
  let speed := fun xx zz => (measureSlice points param xx zz).speed
  let rate := timeRate param time
  let normal := sliceNormal points time label
  let along := tangent points time label
  let angular := firstAngular points time label
  let jet := secondAngular points time label
  let tick := fun index : Fin 3 => clock param time (active index)
  let speedX := derivAxis 0 speed time label
  let speedZ := derivAxis 1 speed time label
  let metric := tubeMetric points param
  let site := center time label 0
  have frame : Frame points param time label := fitted_frame tube inside
  have frames : FrameOn points param := fun _ _ hl => fitted_frame tube hl
  have smooth := fitted_smooth tube (time, label)
  have rateNe : rate ≠ 0 := by dsimp [rate, timeRate]; positivity
  have lengthNe : sl.length ≠ 0 := frame.positive.ne'
  have normalUnit : ⟪normal, normal⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, frame.normalUnit]; norm_num
  have timeP : rate • angular 0 = sl.speed • normal + (sl.drift * sl.length) • along := frame.timePoint
  have angleP : angular 1 = sl.length • along := frame.angularPoint
  let coords (timePart anglePart normalPart : ℝ) : Coords 3 :=
    ![timePart * rate, anglePart / sl.length - timePart * sl.drift, normalPart - timePart * sl.speed]
  have pushClock (timePart anglePart normalPart : ℝ) :
      ∑ index, coords timePart anglePart normalPart index * tick index = timePart := by
    simp [Fin.sum_univ_three, coords, tick, clock, active, rate, (show timeRate param time ≠ 0 from rateNe)]
  have pushAngular (timePart anglePart normalPart : ℝ) :
      ∑ index, coords timePart anglePart normalPart index • angular index = anglePart • along + normalPart • normal := by
    rw [Fin.sum_univ_three]
    change (timePart * rate) • angular 0 + (anglePart / sl.length - timePart * sl.drift) • angular 1 +
      (normalPart - timePart * sl.speed) • normal = _
    rw [mul_smul, timeP, angleP, smul_smul (anglePart / sl.length - timePart * sl.drift),
      sub_mul, div_mul_cancel₀ _ lengthNe]; module
  have dualAngular : ∑ index, coords (-sl.speed) 0 1 index • angular index = normal := by simp [pushAngular]
  have dualPair (index : Fin 3) : -sl.speed * tick index + ⟪normal, angular index⟫_ℝ = if index = 2 then 1 else 0 := by
    fin_cases index
    · have speedEq : sl.speed = rate * ⟪normal, angular 0⟫_ℝ := by
        change ⟪rate • angular 0, normal⟫_ℝ = _
        rw [real_inner_smul_left, real_inner_comm]
      change -sl.speed * rate⁻¹ + ⟪normal, angular 0⟫_ℝ = 0
      rw [speedEq]; field_simp [rateNe]; ring
    · change -sl.speed * 0 + ⟪normal, angular 1⟫_ℝ = 0
      rw [angleP, real_inner_smul_right, frame.normalTangent]; ring
    · change -sl.speed * 0 + ⟪normal, normal⟫_ℝ = 1
      rw [normalUnit]; ring
  have tensor : tensorBounds points param site := cylinder.metric time label 0 inside (by norm_num)
  have invertible : IsUnit (metric site).det := by
    by_contra singular
    have lower : 1 ≤ (metric site)⁻¹ 2 2 := tensor.1
    rw [Matrix.nonsing_inv_apply_not_isUnit _ singular] at lower
    norm_num at lower
  let vec := coords temporal meridian 0
  let coeff := fun row col => sl.speed * clockJet param time row col - ⟪normal, jet row col⟫_ℝ
  have bound := certificate_on_plane (metric := metric) (site := site) (clock := tick) (angular := angular)
    (angularJet := jet) invertible (active_metric frame) (cross_metric frame) (pushClock (-sl.speed) 0 1)
    dualAngular dualPair (koszul_entry positive smooth frames inside) tensor.2.2.1 vec
  change |∑ row, vec row * ∑ col, vec col * coeff row col| ≤ 12 *
    ((∑ index, vec index * tick index) ^ 2 + ‖∑ index, vec index • angular index‖ ^ 2) at bound
  obtain ⟨normalXX, normalXZ, normalZZ, normalXH, normalZH, normalHH⟩ :=
    SlabCenterNormalJets.contractions positive smooth frame
  have coeffXX : rate ^ 2 * coeff 0 0 = -(rate * speedX + sl.drift * speedZ + sl.curv 0 * (sl.drift * sl.length) ^ 2) := by
    change rate ^ 2 * (sl.speed * deriv (fun arg => (timeRate param arg)⁻¹) time - ⟪normal, jet 0 0⟫_ℝ) = _
    linear_combination -normalXX
  have coeffXZ : rate * coeff 0 1 = -(speedZ + sl.curv 0 * sl.drift * sl.length ^ 2) := by
    change rate * (sl.speed * 0 - ⟪normal, jet 0 1⟫_ℝ) = _
    linear_combination -normalXZ
  have coeffZZ : coeff 1 1 = -(sl.curv 0 * sl.length ^ 2) := by
    change sl.speed * 0 - ⟪normal, jet 1 1⟫_ℝ = _
    rw [show ⟪normal, jet 1 1⟫_ℝ = _ from normalZZ]; ring
  have zeroXH : coeff 0 2 = 0 := by change sl.speed * 0 - ⟪normal, jet 0 2⟫_ℝ = 0; rw [show ⟪normal, jet 0 2⟫_ℝ = 0 from normalXH]; ring
  have zeroZH : coeff 1 2 = 0 := by change sl.speed * 0 - ⟪normal, jet 1 2⟫_ℝ = 0; rw [show ⟪normal, jet 1 2⟫_ℝ = 0 from normalZH]; ring
  have zeroHH : coeff 2 2 = 0 := by change sl.speed * 0 - ⟪normal, jet 2 2⟫_ℝ = 0; rw [show ⟪normal, jet 2 2⟫_ℝ = 0 from normalHH]; ring
  have symm (row col : Fin 3) : coeff row col = coeff col row := by
    dsimp only [coeff, jet]; rw [clockJet_symm param time row col, second_symm points time label row col]
  have form : (∑ row, vec row * ∑ col, vec col * coeff row col) =
      (sl.drift * speedZ - rate * speedX) * temporal ^ 2 -
        2 * (speedZ / sl.length) * temporal * meridian - sl.curv 0 * meridian ^ 2 := by
    calc
      _ = temporal ^ 2 * (rate ^ 2 * coeff 0 0) +
          2 * temporal * (meridian / sl.length - temporal * sl.drift) * (rate * coeff 0 1) +
          (meridian / sl.length - temporal * sl.drift) ^ 2 * coeff 1 1 := by
        simp only [Fin.sum_univ_three, symm 2 0, symm 2 1, symm 1 0, zeroXH, zeroZH, zeroHH,
          mul_zero, add_zero]
        simp only [vec, coords, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
      _ = _ := by rw [coeffXX, coeffXZ, coeffZZ]; field_simp [lengthNe]; ring
  rw [form] at bound
  change |(sl.drift * speedZ - rate * speedX) * temporal ^ 2 - 2 * (speedZ / sl.length) * temporal * meridian -
    sl.curv 0 * meridian ^ 2| ≤ 12 * (temporal ^ 2 + meridian ^ 2)
  simpa only [vec, pushClock, pushAngular, zero_smul, add_zero, norm_smul, Real.norm_eq_abs,
    show ‖along‖ = 1 from frame.tangentUnit, mul_one, sq_abs] using bound

end Cartan.Proof
