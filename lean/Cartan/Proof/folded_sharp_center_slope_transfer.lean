import Cartan.Spec.folded_sharp_center_slope_transfer
import Cartan.Lib.FoldedHessianPreparedCoefficients
import Cartan.Proof.folded_sharp_center_slope_transfer.Differential
import Cartan.Proof.folded_sharp_center_slope_transfer.Length
import Cartan.Proof.folded_sharp_center_slope_transfer.Dual

noncomputable section

open Set Filter Topology

namespace Cartan.FoldedSharpMeridianTransfer

open Folded FoldedContactGram FoldedChamberHessianFiber

theorem pointwise_bound {sectionMap : Field (Vec 4)} {height : Field ℝ} {param time label bound : ℝ}
    (paramPos : 0 < param) (inside : label ∈ Ioo (0 : ℝ) (Real.pi / 6))
    (frame : Frame (sectionSlice sectionMap) param time label)
    (budget : (dataAt (sectionSlice sectionMap) param time label).WithinBudget)
    (smooth : DifferentiableAt ℝ (Function.uncurry height) (time,label))
    (size : |height time label| ≤ 1 / 2 ^ 23) (nonneg : 0 ≤ bound) (small : bound < 1)
    (intrinsic : FoldedSharpStripEstimates.GraphSlopeLE param sectionMap height bound) :
    √(SharpContinuation.slopeSq param sectionMap height time label) ≤
      (1 + 24 / 2 ^ 23) * bound / (1 - bound) := by
  let points := sectionSlice sectionMap
  let slice := measureSlice points param time label
  let rate := timeRate param time
  let gradient := speedRate points param time label / slice.length
  let radialJet := derivAxis 0 height time label
  let angularJet := derivAxis 1 height time label
  have ratePos : 0 < rate := by dsimp [rate, timeRate]; positivity
  have width : 0 < slice.length := frame.positive
  have shapeSum := Finset.single_le_sum (fun (index : Fin 4) (_ : index ∈ Finset.univ) =>
    sq_nonneg (slice.curv index)) (Finset.mem_univ (0 : Fin 4))
  have shape : |slice.curv 0| ≤ 12 := by
    apply (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 12)).mp
    rw [sq_abs]
    exact shapeSum.trans (budget.1.trans (by norm_num))
  have grad : |gradient| ≤ 12 := budget.2.2.trans (by norm_num)
  change √((rate * radialJet - slice.drift * angularJet) ^ 2 / (1 + slice.speed ^ 2) +
    angularJet ^ 2 / slice.length ^ 2) ≤ _
  rw [← div_pow]
  apply dual_norm_bound (div_nonneg (mul_nonneg (by norm_num) nonneg) (sub_nonneg.mpr small.le))
  intro clock slide
  let angular := slide / slice.length - clock * slice.drift
  let along := tangent points time label
  let normal := sliceNormal points time label
  let motion := meridianD points time label (clock * rate) angular
  let normalMotion := meridianD (sliceNormal points) time label (clock * rate) angular
  have slideEq : clock * (slice.drift * slice.length) + angular * slice.length = slide := by
    dsimp only [angular]; field_simp [width.ne'] <;> ring
  have normalSlide : clock * (-gradient - slice.curv 0 * slice.drift * slice.length) +
      angular * (-slice.curv 0 * slice.length) = -(slice.curv 0 * slide) - clock * gradient := by
    linear_combination -slice.curv 0 * slideEq
  have pointTime : rate • derivAxis 0 points time label = slice.speed • normal +
      (slice.drift * slice.length) • along := frame.timePoint
  have normalTime : rate • derivAxis 0 (sliceNormal points) time label = (-slice.speed) • points time label +
      (-gradient - slice.curv 0 * slice.drift * slice.length) • along := frame.timeNormal
  have motionEq : motion = (clock * slice.speed) • normal + slide • along := by
    calc
      _ = (clock * slice.speed) • normal + (clock * (slice.drift * slice.length) + angular * slice.length) • along := by
        dsimp only [motion, meridianD]; rw [mul_smul, pointTime, frame.angularPoint] <;> module
      _ = _ := by rw [slideEq]
  have normalEq : normalMotion = (-(clock * slice.speed)) • points time label +
      (-(slice.curv 0 * slide) - clock * gradient) • along := by
    calc
      _ = (-(clock * slice.speed)) • points time label + (clock * (-gradient - slice.curv 0 * slice.drift * slice.length) +
          angular * (-slice.curv 0 * slice.length)) • along := by
        dsimp only [normalMotion, meridianD]; rw [mul_smul, normalTime, frame.angularNormal] <;> module
      _ = _ := by rw [normalSlide]
  let heightVel := (clock * rate) * radialJet + angular * angularJet
  have lengthBound := length_on_frame (heightVel := heightVel) frame.pointUnit frame.normalUnit frame.tangentUnit
    frame.pointNormal frame.pointTangent frame.normalTangent motionEq normalEq shape grad size
  have tested := intrinsic time label inside (clock * rate) angular
  change |heightVel| ≤ bound * √(((clock * rate) / rate) ^ 2 +
    ‖meridianD (graph points height) time label (clock * rate) angular‖ ^ 2) at tested
  rw [mul_div_cancel_right₀ _ ratePos.ne', graph_derivative frame smooth] at tested
  have combined := tested.trans (mul_le_mul_of_nonneg_left lengthBound nonneg)
  have heightEq : heightVel = clock * (rate * radialJet - slice.drift * angularJet) +
      slide * (angularJet / slice.length) := by dsimp only [heightVel, angular]; ring
  rw [heightEq] at combined
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr small)]
  linarith only [combined]

end Cartan.FoldedSharpMeridianTransfer

namespace Cartan.Proof

theorem folded_sharp_center_slope_transfer : Cartan.Spec.folded_sharp_center_slope_transfer := by
  intro moving dim dimension
  let param := SharpContinuation.parameter dim
  have paramPos : 0 < param := by
    have size : (8 : ℝ) ≤ (dim : ℝ) := by exact_mod_cast dimension
    exact div_pos (by norm_num) (by linarith : 0 < (dim : ℝ) - 1)
  dsimp only
  intro tube cylinder
  obtain ⟨cutoff, positive, coefficients⟩ := FoldedHessianPreparedCoefficients.prepared_coefficients
    moving dim dimension tube cylinder 1 (by norm_num)
  refine ⟨cutoff, positive, ?_⟩
  intro rows force ready height smooth gate bound nonneg small intrinsic time label inside
  obtain ⟨_, regular, _, budgets⟩ := coefficients rows force ready
  let points := Folded.sectionSlice (Folded.roundSection moving rows)
  let strip := (univ : Set ℝ) ×ˢ Ioo (0 : ℝ) (Real.pi / 6)
  have near : strip ∈ 𝓝 (time,label) := (isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, inside⟩
  have centerSmooth := (regular.1 (time,label) ⟨mem_univ _, inside⟩).contDiffAt near
  have unit : ∀ᶠ arg : ℝ × ℝ in 𝓝 (time,label), ‖points arg.1 arg.2‖ = 1 :=
    eventually_of_mem near fun arg member => (regular.2 arg.1 arg.2 member.2).1
  have frame := FoldedContactRegularFrame.of_regular param centerSmooth unit
    (norm_pos_iff.mp (regular.2 time label inside).2.1)
  have heightDiff := ((smooth (time,label) ⟨mem_univ _, inside⟩).contDiffAt near).differentiableAt (by simp)
  exact FoldedSharpMeridianTransfer.pointwise_bound paramPos inside frame (budgets time label inside)
    heightDiff (gate time label ⟨by linarith [inside.1, Real.pi_pos], inside.2.le⟩) nonneg small intrinsic

end Cartan.Proof
