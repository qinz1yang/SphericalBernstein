import Cartan.Lib.FoldedAngularSpeedCofactor
import Cartan.Proof.buffered_meridian_signed_axial_slope

noncomputable section

open Function Filter Set Topology
open scoped ContDiff InnerProductSpace

namespace Cartan.FoldedMeridianSourceOrientation

open Folded FoldedCenterPreparation FoldedLogMeridianModel FoldedLogMeridianWeights FoldedAngularSpeedCofactor

private theorem negative_direction {scale : ℝ} (negative : scale < 0) (value : Vec 4) :
    direction (scale • value) = -direction value := by
  simp only [direction,norm_smul,Real.norm_eq_abs,abs_of_neg negative,mul_inv_rev,smul_smul]
  rw [← neg_smul]
  congr 1
  field_simp [negative.ne]

theorem chart_normal {source target : Field (Vec 4)} {clock : ℝ × ℝ → ℝ} {site : ℝ × ℝ}
    (cs : DifferentiableAt ℝ clock site)
    (negative : deriv (fun arg => clock (arg,site.2)) site.1 < 0)
    (ds : DifferentiableAt ℝ (uncurry target) (clock site,site.2))
    (germ : uncurry source =ᶠ[𝓝 site] (uncurry target) ∘ (fun arg => (clock arg,arg.2))) :
    compactNormal source site.1 site.2 = -compactNormal target (clock site) site.2 := by
  let dest := (clock site,site.2)
  let linear := fderiv ℝ (uncurry target) dest
  let radial := fderiv ℝ clock site
  let scale := radial (1,0)
  let shear := radial (0,1)
  have betaLine := (hasDerivAt_id site.1).prodMk (hasDerivAt_const site.1 site.2)
  have labelLine := (hasDerivAt_const site.2 site.1).prodMk (hasDerivAt_id site.2)
  have scaleEq : deriv (fun arg => clock (arg,site.2)) site.1 = scale := (cs.hasFDerivAt.comp_hasDerivAt _ betaLine).deriv
  have sign : scale < 0 := scaleEq ▸ negative
  have ck := cs.hasFDerivAt.prodMk (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have joint := (ds.hasFDerivAt.comp site ck).congr_of_eventuallyEq germ
  have cols (index : Fin 2) : derivAxis index target dest.1 dest.2 =
      linear (FoldedContactFrameCalculus.axisVector index) := FoldedContactFrameCalculus.partial_eq ds index
  have first : derivAxis 0 source site.1 site.2 = scale • derivAxis 0 target dest.1 dest.2 := by
    rw [cols]
    have along := (joint.comp_hasDerivAt _ betaLine).deriv
    change derivAxis 0 source site.1 site.2 = linear (scale,0) at along
    rw [along,← map_smul]
    congr 1
    change (scale,0) = scale • ((1,0) : ℝ × ℝ)
    ext <;> simp
  have second : derivAxis 1 source site.1 site.2 = shear • derivAxis 0 target dest.1 dest.2 +
      derivAxis 1 target dest.1 dest.2 := by
    rw [cols,cols]
    have across := (joint.comp_hasDerivAt _ labelLine).deriv
    change derivAxis 1 source site.1 site.2 = linear (shear,1) at across
    rw [across,← map_smul,← map_add]
    congr 1
    change (shear,1) = shear • ((1,0) : ℝ × ℝ) + (0,1)
    ext <;> simp
  have point : source site.1 site.2 = target dest.1 dest.2 := germ.self_of_nhds
  change direction (FoldedMeridianCofactor.areaNormal (source site.1 site.2) _ _) =
    -direction (FoldedMeridianCofactor.areaNormal (target dest.1 dest.2) _ _)
  rw [point,first,second,triangular,negative_direction sign]

private theorem log_derivative_positive {value : ℝ} (inside : value ∈ Ioo (0 : ℝ) 1) :
    0 < deriv FoldedEndpointRadialWeights.logRadius value := by
  have rad : 0 < 1-value^2 := by nlinarith [mul_pos (sub_pos.mpr inside.2) (show 0 < 1+value by linarith [inside.1])]
  have root := Real.sqrt_pos.mpr rad
  have den := ((hasDerivAt_const value (1 : ℝ)).sub ((hasDerivAt_id value).pow 2)).sqrt rad.ne'
  have d := ((hasDerivAt_id value).div den root.ne').log (div_pos inside.1 root).ne'
  rw [show deriv FoldedEndpointRadialWeights.logRadius value = _ from d.deriv]
  change 0 < ((1 * √(1-value^2) - value * ((0 - 2 * value ^ (2-1:ℕ) * 1) / (2 * √(1-value^2)))) /
    √(1-value^2)^2) / (value / √(1-value^2))
  have hv := inside.1
  apply div_pos (div_pos _ (sq_pos_of_pos root)) (div_pos hv root)
  have neg : (0 - 2 * value ^ (2-1:ℕ) * 1) / (2 * √(1-value^2)) < 0 :=
    div_neg_of_neg_of_pos (by simpa using (mul_pos (by norm_num : (0:ℝ) < 2) hv)) (by positivity)
  linarith only [mul_neg_of_pos_of_neg hv neg,root]

set_option maxHeartbeats 900000 in
theorem model_normal {moving : MovingData} {param : ℝ} (hp : 0 < param) (tube : BufferedTube moving param)
    {rows : BandRows} (regular : ∀ band, ContDiff ℝ ∞ (rows band)) (buffer : SectionBuffer (roundSection moving rows))
    (height : Field ℝ) (time label : ℝ) (inside : label ∈ Ioo (0 : ℝ) (Real.pi / 6))
    (diff : DifferentiableAt ℝ (uncurry (model param (roundSection moving rows) height)) (time,label)) :
    let sectionMap := roundSection moving rows
    compactNormal (physicalAngularGraph param sectionMap height) (sectionBeta sectionMap time label) label =
      -compactNormal (model param sectionMap height) time label := by
  intro sectionMap
  let beta := sectionBeta sectionMap time label
  let site := (beta,label)
  let entry := FoldedEndpointGraphChart.entry sectionMap
  let clock := FoldedEndpointRadialWeights.logRadius ∘ entry
  have valid : label ∈ SharpContinuation.labels := ⟨by linarith [Real.pi_pos,inside.1],inside.2.le⟩
  obtain ⟨hb,hpos,level⟩ := FoldedSquareInverse.sectionBeta_facts buffer time valid
  have key : clock site = time := log_of_level hpos level
  obtain ⟨_,he,es⟩ := FoldedEndpointGraphChart.sample_data tube regular buffer site hb valid
  have logDiff := ((FoldedEndpointRadialWeights.smooth_weights hp he).1.differentiableAt (by simp))
  have cs : DifferentiableAt ℝ clock site := logDiff.comp site (es.differentiableAt (by simp))
  have sine := Real.sin_pos_of_pos_of_lt_pi hb.1 (by linarith [Real.pi_pos,hb.2])
  have ss := FoldedEndpointRegularSlice.round_smooth tube regular (site := site) (sq_pos_of_pos sine)
  have descent := Proof.buffered_meridian_signed_axial_slope sectionMap buffer.radial site ⟨⟨hb.1,hb.2.le⟩,valid⟩ (ss.of_le (by simp))
  have line : DifferentiableAt ℝ (fun arg => entry (arg,site.2)) site.1 :=
    (es.differentiableAt (by simp)).comp (f := fun arg : ℝ => (arg,site.2)) site.1
      (differentiableAt_id.prodMk (differentiableAt_const _))
  have sign : deriv (fun arg => clock (arg,site.2)) site.1 < 0 := by
    rw [show deriv (fun arg => clock (arg,site.2)) site.1 = _ from (logDiff.hasDerivAt.comp site.1 line.hasDerivAt).deriv]
    exact mul_neg_of_pos_of_neg (log_derivative_positive he) descent
  have hood : Ioo (0 : ℝ) (Real.pi / 2) ×ˢ Ioo (0 : ℝ) (Real.pi / 6) ∈ 𝓝 site :=
    (isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hb,inside⟩
  have germ : uncurry (physicalAngularGraph param sectionMap height) =ᶠ[𝓝 site]
      uncurry (model param sectionMap height) ∘ (fun arg => (clock arg,arg.2)) := by
    filter_upwards [hood] with arg member
    have argLabel : arg.2 ∈ SharpContinuation.labels := ⟨by linarith only [member.2.1,Real.pi_pos],member.2.2.le⟩
    simp only [Function.comp_apply, Function.uncurry_apply_pair, clock, entry, FoldedEndpointGraphChart.entry]
    exact FoldedLogMeridianModel.sample_coordinates sectionMap hp height arg.1 arg.2
      (FoldedMeridianUndilation.roundSection_unit moving rows (beta := arg.1) tube argLabel)
      (FoldedEndpointRadialWeights.source_entry buffer member.1 argLabel)
  have reg : DifferentiableAt ℝ (uncurry (model param sectionMap height)) (clock site,site.2) := by
    rw [key]; exact diff
  simpa only [key] using chart_normal cs sign reg germ

end Cartan.FoldedMeridianSourceOrientation
