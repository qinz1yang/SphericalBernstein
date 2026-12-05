import Cartan.Spec.folded_short_graph_meridian_ray_orientation
import Cartan.Lib.FoldedAngularRayIsolation
import Cartan.Lib.FoldedShortRayPropagation
import Cartan.Lib.FoldedBracketingCoefficients

noncomputable section

open Set Function Filter Topology InnerProductSpace
open scoped ContDiff InnerProductSpace

namespace Cartan.Proof

open Round Folded SharpContinuation FoldedCenterPreparation FoldedShortAngularCover FoldedGateNormalChart
open FoldedAngularRayIsolation FoldedGateChamberOrientation FoldedAngularSpliceAssembly
open FoldedMeridianLevelConormal RoundGraphRayResidual NormalTube

set_option maxHeartbeats 4000000

theorem folded_short_graph_meridian_ray_orientation : Cartan.Spec.folded_short_graph_meridian_ray_orientation := by
  intro moving dim dimension
  cases dim with
  | zero => omega
  | succ size =>
    intro param tube rows cap sectionMap buffer base height normal pres signed aligned
    let dim := size+1
    have positive : 0 < param := (FoldedBracketingCoefficients.parameters dimension).1
    have regular := fun band => (cap band).1
    let label := Real.pi/12
    have insideLabel : label ∈ Ioo (0:ℝ) (Real.pi/6) := ⟨by dsimp [label]; positivity,by dsimp [label]; linarith [Real.pi_pos]⟩
    have valid : label ∈ labels := ⟨by linarith [insideLabel.1,Real.pi_pos],insideLabel.2.le⟩
    let beta := sectionBeta sectionMap 0 label
    let site := (beta,label)
    have inside : site ∈ chamber := ⟨(FoldedSquareInverse.sectionBeta_facts buffer 0 valid).1,insideLabel⟩
    let physical := physicalAngularGraph param sectionMap
    let line := sample param sectionMap 0 label
    let curve := place size ∘ line
    let gate := Icc (-(1/2^23:ℝ)) (1/2^23)
    let start := height 0 label
    have lineSmooth : ContDiff ℝ ∞ line := sample_smooth (dim := size+1) 0 label
    have curveSmooth : ContDiff ℝ ∞ curve := (place size).contDiff.comp lineSmooth
    have placed (angle : Field ℝ) : curve (angle 0 label) = place size (uncurry (physical angle) site) := by
      dsimp only [curve,line,Function.comp_apply,uncurry,site,physical,beta]
      apply congrArg (place size)
      exact (sample_model (dim := size+1) (time := 0) positive tube buffer valid angle).trans (FoldedLogMeridianModel.model_eq_sample positive tube buffer angle 0 valid).2
    have pairing (angle : Field ℝ) (smooth : ChamberSmooth angle) (small : |angle 0 label| ≤ 1/2^23) :
        0 < inner ℝ (place size (uncurry (compactNormal (physical angle)) site)) (deriv curve (angle 0 label)) := by
      let amount := angle 0 label
      have rate : deriv curve amount = place size (deriv line amount) :=
        ((place size).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt amount (lineSmooth.differentiable (by simp) amount).hasDerivAt).deriv
      rw [rate,(place size).inner_map_map,real_inner_comm]
      dsimp only [uncurry,site,physical,beta]
      exact angular_pair_pos (dim := size+1) positive tube cap buffer smooth insideLabel small
    have member : curve start ∈ inSpace base := by
      rw [show curve start = _ from placed height]
      change meridianPoint (baseAxis size) (uncurry (physical height) site) ∈ inSpace base
      simpa only [FoldedOrbitSymmetries.act_identity] using contains positive tube regular buffer pres site inside (baseAxis size) (baseAxis_unit size) 1
    have unique (amount : ℝ) (bound : amount ∈ gate) (hit : curve amount ∈ inSpace base) : amount = start := by
      have small : |amount| ≤ 1/2^18 := (abs_le.mpr bound).trans (by norm_num)
      dsimp only [curve,comp_apply,line,sectionMap,param] at hit
      exact height_of_sample positive tube regular buffer pres (time := 0) valid small (baseAxis size) (baseAxis_unit size) hit
    obtain ⟨width,coordinates⟩ := exists_tubeData signed.closed signed.unit
    obtain ⟨coord⟩ := exists_readout coordinates
    have shortZero : |(0:ℝ)| < width := by simpa using coordinates.pos
    have zeroReg : ContDiff ℝ ∞ (0 : Vec (dim+6) → ℝ) := contDiff_const
    have onBase (point : Vec (dim+6)) (hit : point ∈ inSpace base) : coord.angle point = 0 := by
      simpa only [normalPoint,Real.cos_zero,Real.sin_zero,one_smul,zero_smul,add_zero] using (coord.value hit shortZero).2
    have angleSmooth : ContDiffAt ℝ 4 coord.angle (curve start) := by
      simpa only [normalPoint,Real.cos_zero,Real.sin_zero,one_smul,zero_smul,add_zero] using (coord.smooth _ member 0 shortZero).2
    have angleRadial : inner ℝ (gradient coord.angle (curve start)) (curve start) = 0 := by
      simpa only [Readout.residual_zero,normalPoint,Real.cos_zero,Real.sin_zero,one_smul,zero_smul,add_zero] using coord.gradient_radial member shortZero zeroReg
    have angleRay : inner ℝ (gradient coord.angle (curve start)) (normal (curve start)) = 1 := by
      simpa only [Readout.residual_zero,normalPoint,normalDirection,Real.cos_zero,Real.sin_zero,neg_zero,one_smul,zero_smul,add_zero,zero_add] using coord.gradient_ray member shortZero zeroReg
    have baseOriented : normal (curve start) = place size (uncurry (compactNormal (physical height)) site) := by
      rw [show curve start = _ from placed height]
      dsimp only [uncurry,site]
      exact aligned beta label inside (baseAxis size) (baseAxis_unit size)
    let origin := place size (uncurry (physical height) site)
    have originEq : origin = curve start := (placed height).symm
    have diffAt : DifferentiableAt ℝ coord.angle origin := by rw [originEq]; exact angleSmooth.differentiableAt (by decide)
    have radialAt : inner ℝ (gradient coord.angle origin) origin = 0 := by rw [originEq]; exact angleRadial
    dsimp only [origin,physical,param,sectionMap] at diffAt radialAt
    obtain ⟨_,normalUnit,scalar,multiple⟩ := presentation_multiple (size := size) (moving := moving) (rows := rows) (height := height) positive tube regular buffer pres (level := coord.angle) onBase site inside diffAt radialAt
    change scalar • place size (uncurry (compactNormal (physical height)) site) = gradient coord.angle (place size (uncurry (physical height) site)) at multiple
    rw [← placed height] at multiple
    have unit : ‖place size (uncurry (compactNormal (physical height)) site)‖ = 1 := ((place size).norm_map _).trans normalUnit
    rw [baseOriented,← multiple,real_inner_smul_left,real_inner_self_eq_norm_sq,unit,one_pow,mul_one] at angleRay
    have startPos : 0 < fderiv ℝ coord.angle (curve start) (deriv curve start) := by
      rw [← inner_gradient_left,← multiple,angleRay,one_smul]
      exact pairing height pres.smoothHeight (pres.jet.1 0 label valid)
    obtain ⟨radius,hr,hw,atAnchor⟩ := transverse_at_anchor coordinates coord curveSmooth isCompact_Icc member unique startPos
    refine ⟨radius,hr,?_⟩
    intro offset angle smooth jet presented
    have sizeBound (point : Vec (dim+6)) (hit : point ∈ inSpace base) : |offset point| < radius := by
      simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using jet 0 (by decide) point hit
    have slopeBound (point : Vec (dim+6)) (hit : point ∈ inSpace base) : ‖fderiv ℝ offset point‖ < radius := by
      simpa only [norm_iteratedFDeriv_one] using jet 1 (by decide) point hit
    have short := fun point hit => (sizeBound point hit).trans_le hw
    apply FoldedShortRayPropagation.transport positive tube regular buffer presented signed coordinates short
    obtain ⟨foot,footMem,same⟩ := FoldedShortRayPropagation.exists_foot positive tube regular buffer presented inside
    have gateMem : angle 0 label ∈ gate := abs_le.mp (presented.jet.1 0 label valid)
    have good := atAnchor offset smooth _ gateMem foot footMem (sizeBound foot footMem) (slopeBound foot footMem)
      (same.trans (placed angle).symm)
    rw [placed angle] at good
    exact FoldedShortRayPropagation.propagate positive tube regular buffer presented coord smooth short inside
      (pairing angle presented.smoothHeight (presented.jet.1 0 label valid)) good

end Cartan.Proof
