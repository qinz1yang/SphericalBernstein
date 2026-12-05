import Cartan.Lib.FoldedEndpointGraphChart
import Cartan.Lib.PhysicalChamberJets
import Cartan.Lib.ShortMeridianFrame
import Cartan.Proof.buffered_meridian_signed_axial_slope

noncomputable section

open Set Function Filter Topology
open scoped ContDiff InnerProductSpace

set_option maxHeartbeats 800000

namespace Cartan.FoldedEndpointMeridianRank

open Folded FoldedEndpointAngularFrame FoldedEndpointGraphChart FoldedEndpointRadialWeights

theorem axial_derivative {param value : ℝ} (hp : 0 < param) (inside : value ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (axial param) (param / weight param value^3) value := by
  have wp := (entries hp inside).2.1
  have den : 0 < param + (1-param)*value^2 := Real.sqrt_pos.mp wp
  have ws : weight param value ^ 2 = param + (1-param)*value^2 := Real.sq_sqrt den.le
  have along := (((hasDerivAt_id value).pow 2).const_mul (1-param)).const_add param
  have dw := along.sqrt den.ne'
  have da := (hasDerivAt_id value).div dw wp.ne'
  apply da.congr_deriv
  change (1 * weight param value - value * ((1-param)*(2*value^(2-1)*1)/(2*weight param value))) / weight param value ^ 2 = _
  field_simp [wp.ne']; linear_combination ws

theorem angular_derivative_ne {curve : ℝ → Vec 3} (chart : FoldedMeridian.SignedSection curve)
    (immersed : ∀ arg ∈ SharpContinuation.labels, deriv curve arg ≠ 0) {label : ℝ}
    (inside : label ∈ Ioo (0 : ℝ) (Real.pi/6)) {height : ℝ → ℝ} (heightD : DifferentiableAt ℝ height label)
    (fixed : deriv (fun arg => Real.cos (height label) • curve arg + Real.sin (height label) •
      FoldedMeridianParallelFrame.normalOf curve arg) label ≠ 0) :
    deriv (fun arg => Real.cos (height arg) • curve arg + Real.sin (height arg) •
      FoldedMeridianParallelFrame.normalOf curve arg) label ≠ 0 := by
  let normal := FoldedMeridianParallelFrame.normalOf curve
  let vel := deriv curve label
  let curv := ⟪deriv (deriv curve) label, normal label⟫_ℝ / ‖vel‖ ^ 2
  let heightAt := height label
  let cosine := Real.cos heightAt
  let sine := Real.sin heightAt
  have valid : label ∈ SharpContinuation.labels := ⟨by linarith [inside.1,Real.pi_pos],inside.2.le⟩
  have vd := ((chart.contDiffAt label valid).differentiableAt (by norm_num)).hasDerivAt
  have nd : HasDerivAt normal ((-curv) • vel) label := by
    have diff := FoldedMeridianParallelFrame.normal_differentiable chart valid (immersed _ valid)
    rw [← FoldedMeridianParallelFrame.normal_rate chart immersed valid]; exact diff.hasDerivAt
  have constD := (vd.const_smul cosine).add (nd.const_smul sine)
  have nonzero : cosine • vel + sine • ((-curv) • vel) ≠ 0 := constD.deriv ▸ fixed
  have normVel : 0 < ‖vel‖ := norm_pos_iff.mpr (immersed _ valid)
  have dotPos : 0 < ⟪vel,vel⟫_ℝ := real_inner_self_pos.mpr (immersed _ valid)
  have ortho : ⟪curve label,vel⟫_ℝ = 0 := by
    have eqn : (fun value => ⟪curve value,curve value⟫_ℝ) =ᶠ[𝓝 label] (fun _ => (1:ℝ)) := by
      filter_upwards [Ioo_mem_nhds inside.1 inside.2] with arg h
      rw [real_inner_self_eq_norm_sq,chart.norm_eq_one _ ⟨by linarith [h.1,Real.pi_pos],h.2.le⟩,one_pow]
    have rate := ((vd.inner ℝ vd).congr_of_eventuallyEq eqn.symm).unique (hasDerivAt_const label 1)
    change ⟪curve label,vel⟫_ℝ + ⟪vel,curve label⟫_ℝ = 0 at rate
    linarith only [rate,real_inner_comm vel (curve label)]
  have normalOrth : ⟪normal label,vel⟫_ℝ = 0 := by
    have eqn := ShortMeridianFrame.normal_orthogonal (curve label) vel
    change ⟪normal label,‖vel‖⁻¹ • vel⟫_ℝ = 0 at eqn
    rw [real_inner_smul_right,mul_eq_zero] at eqn
    exact eqn.resolve_left (inv_ne_zero normVel.ne')
  have varied := (heightD.hasDerivAt.cos.smul vd).add (heightD.hasDerivAt.sin.smul nd)
  intro zero
  have total := varied.deriv.symm.trans zero
  have dot := congrArg (fun arg : Vec 3 => ⟪arg,vel⟫_ℝ) total
  change ⟪(cosine • vel + _ • curve label) + (sine • ((-curv) • vel) + _ • normal label),vel⟫_ℝ = ⟪0,vel⟫_ℝ at dot
  simp only [inner_add_left,real_inner_smul_left,ortho,normalOrth,inner_zero_left,mul_zero,add_zero] at dot
  apply nonzero
  rw [smul_smul,← add_smul]
  have scalar : cosine + sine * -curv = 0 := by
    apply (mul_eq_zero.mp (show (cosine + sine * -curv) * ⟪vel,vel⟫_ℝ = 0 by linarith only [dot])).resolve_right dotPos.ne'
  rw [scalar,zero_smul]

theorem cylinder_angular_ne {data : MovingData} {param : ℝ} (tube : BufferedTube data param)
    {rows : BandRows} (regular : ∀ band, ContDiff ℝ ∞ (rows band))
    (buffer : FoldedCenterPreparation.SectionBuffer (roundSection data rows)) {time label : ℝ}
    (inside : label ∈ Ioo (0 : ℝ) (Real.pi/6)) {height : Field ℝ} (smooth : SharpContinuation.ChamberSmooth height)
    (bound : |height time label| ≤ 1/2^18) :
    deriv (fun arg => parallelSlice (sectionSlice (roundSection data rows)) time arg (height time arg)) label ≠ 0 := by
  let points := sectionSlice (roundSection data rows)
  have valid : label ∈ SharpContinuation.labels := ⟨by linarith [inside.1,Real.pi_pos],inside.2.le⟩
  have domain : univ ×ˢ Ioo (0 : ℝ) (Real.pi/6) ∈ 𝓝 (time,label) :=
    (isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial,inside⟩
  have heightD : DifferentiableAt ℝ (height time) label :=
    ((smooth.contDiffAt domain).differentiableAt (by simp)).comp label (differentiableAt_const _ |>.prodMk differentiableAt_id)
  obtain ⟨lower,pos,stretch⟩ := buffer.stretches
  have hsq := FoldedSlice.targetLevel_mem time
  have nz := norm_pos_iff.mp (pos.trans_le (stretch _ ⟨hsq.1.le,hsq.2⟩ label valid (height time label) bound).1)
  have same (sectionMap : Field (Vec 4)) : sectionSlice sectionMap time =
      FoldedCenterPreparation.sliceAtSquare sectionMap (FoldedSlice.targetLevel time) := rfl
  have fixed : deriv (fun angle => parallelSlice points time angle (height time label)) label ≠ 0 := by
    simpa only [points,parallelSlice,sliceNormal,derivAxis,ite_eq_right (by decide : (1:Fin 2) ≠ 0),same] using nz
  apply angular_derivative_ne (curve := points time) (log_signed tube regular buffer time)
    (fun _ hl => log_immersed buffer time hl) inside heightD
  exact fixed

end Cartan.FoldedEndpointMeridianRank
