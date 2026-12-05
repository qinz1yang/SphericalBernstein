import Cartan.Lib.CoreSlabRegularProjection
import Cartan.Lib.FoldedEndpointAngularFrame

noncomputable section

open Set Filter Topology
open scoped ContDiff InnerProductSpace

namespace Cartan.SlabRegularRayDifferential

open AngularCylinder Folded FoldedCoreSlab CoreSlabOrbitCoordinates CoreSlabMeridianRates
open FoldedCenterPreparation FoldedContactGram FoldedBindingMatrix BindingCayleyColumns

def regularRays (points : Field (Vec 3)) (param : ℝ) : Set (Point 6) :=
  {pos | ∃ time, Real.exp time ∈ Ioo (1/4 : ℝ) 13 ∧ ∃ label ∈ Ioo (0 : ℝ) (Real.pi/6),
    ∃ angle : ℝ, |angle| < 1/2^22 ∧ ∃ rot : Rotation, pos = sample points param rot false time label angle}

private theorem test_curve {param : ℝ} {points : Field (Vec 3)} {pos vel : Point 6} {site : ℝ}
    {curve : ℝ → Point 6} {field : Point 6 → ℝ} (start : curve site = pos)
    (jet : HasDerivAt curve vel site) (near : ∀ᶠ arg in 𝓝 site, curve arg ∈ regularRays points param)
    (unit : ∀ arg ∈ regularRays points param, ‖arg.2‖ = 1) (reg : DifferentiableAt ℝ field pos)
    (zero : ∀ arg ∈ regularRays points param, field arg = 0) : pairing (grad field pos) vel = 0 := by
  subst pos
  have angular : HasDerivAt (fun arg => (curve arg).2) vel.2 site :=
    (ContinuousLinearMap.snd ℝ ℝ (Vec 6)).hasFDerivAt.comp_hasDerivAt site jet
  have square : (fun arg => ⟪(curve arg).2,(curve arg).2⟫_ℝ) =ᶠ[𝓝 site] fun _ => (1:ℝ) :=
    near.mono fun arg member => by simp [unit _ member]
  have derivZero := (angular.inner ℝ angular).unique ((hasDerivAt_const site (1:ℝ)).congr_of_eventuallyEq square)
  have tangential : IsCylTangent (curve site) vel := by
    unfold IsCylTangent; linarith only [derivZero, real_inner_comm vel.2 (curve site).2]
  rw [dot_grad reg tangential]
  exact (reg.hasFDerivAt.comp_hasDerivAt site jet).unique
    ((hasDerivAt_const site (0:ℝ)).congr_of_eventuallyEq (near.mono fun _ mem => zero _ mem))

theorem detects {data : MovingData} {rows : BandRows} {param : ℝ} (positive : 0 < param)
    (tube : BufferedTube data param) (rowSmooth : ∀ band, ContDiff ℝ ∞ (rows band))
    (buffer : SectionBuffer (roundSection data rows)) :
    let points := sectionSlice (roundSection data rows)
    ∀ pos ∈ regularRays points param, ∀ field : Point 6 → ℝ, DifferentiableAt ℝ field pos →
      (∀ arg ∈ regularRays points param, field arg = 0) → ∀ vec, IsCylTangent pos vec → fderiv ℝ field pos vec = 0 := by
  intro points pos member field reg zero vec tangential
  obtain ⟨time,radial,label,valid,angle,bound,rot,rfl⟩ := member
  let pos := sample points param rot false time label angle
  let embed := lift rot false
  let chart := sample points param rot false
  let error := grad field pos
  let sl := measureSlice points param time label
  let width := sl.length * stretchAt points param time label angle 0
  let normal := FoldedContactGram.ray points time label angle
  let along := FoldedContactGram.tangent points time label
  have labels {arg : ℝ} (interior : arg ∈ Ioo (0:ℝ) (Real.pi/6)) : arg ∈ SharpContinuation.labels :=
    ⟨by linarith [interior.1,Real.pi_pos],interior.2.le⟩
  have unit : ∀ arg ∈ regularRays points param, ‖arg.2‖ = 1 := by
    rintro _ ⟨xx,_,zz,hz,aa,_,rr,rfl⟩
    change ‖rotate rr (insertMeridian (reflect false (parallelSlice points xx zz aa)))‖ = 1
    rw [LinearIsometryEquiv.norm_map]
    have eqn := inner_insert (reflect false (parallelSlice points xx zz aa)) (reflect false (parallelSlice points xx zz aa))
    simp only [real_inner_self_eq_norm_sq, LinearIsometryEquiv.norm_map] at eqn
    have one := FoldedEndpointAngularFrame.parallel_unit tube rowSmooth buffer xx (labels hz) aa
    change ‖parallelSlice points xx zz aa‖ = 1 at one
    rw [one] at eqn
    nlinarith only [eqn, norm_nonneg (insertMeridian (reflect false (parallelSlice points xx zz aa)))]
  have frame : Frame points param time label := by
    apply FoldedContactRegularFrame.of_regular (site := (time,label))
    · exact (FoldedEndpointAngularFrame.log_slice tube rowSmooth buffer time (labels valid)).1.of_le (by simp)
    · have near : ∀ᶠ site : ℝ × ℝ in 𝓝 (time,label), site.2 ∈ Ioo (0:ℝ) (Real.pi/6) :=
        continuous_snd.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds valid)
      exact near.mono fun site mem => (FoldedEndpointAngularFrame.log_slice tube rowSmooth buffer site.1 (labels mem)).2
    · exact FoldedEndpointAngularFrame.log_immersed buffer time (labels valid)
  obtain ⟨lower,lowerPos,estimates⟩ := FoldedInteriorAngularChart.stretch_at_time buffer
  obtain ⟨widthBound,gapBound⟩ := estimates time label angle (labels valid) (bound.le.trans (by norm_num))
  have angular := angular_derivative frame angle
  have widthNe : width ≠ 0 := by
    intro hzero
    change lower ≤ ‖deriv (fun arg => parallelSlice points time arg angle) label‖ at widthBound
    rw [angular.deriv,show sl.length * stretchAt points param time label angle 0 = 0 from hzero,zero_smul,norm_zero] at widthBound
    exact lowerPos.not_ge widthBound
  have tests {curve : ℝ → Point 6} {vel : Point 6} {site : ℝ} (start : curve site = pos)
      (jet : HasDerivAt curve vel site) (near : ∀ᶠ arg in 𝓝 site, curve arg ∈ regularRays points param) :
      pairing error vel = 0 := test_curve start jet near unit reg zero
  have orbitZero (pole : Fin 3) : ⟪(rotate rot).symm error.2, off pole⟫_ℝ = 0 := by
    let value := reflect false (parallelSlice points time label angle)
    have gap : sliceGap value pole ≠ 0 :=
      ((mul_pos lowerPos (FoldedBufferedVolumeRatio.source_gap_positive valid pole)).trans_le (gapBound pole)).ne'
    obtain ⟨coeff,nonzero,motion,start⟩ := orbit_arc value pole gap
    let turning := FoldedEndpointRotationArcs.rotation pole
    let curve := fun step => sample points param (rot * turning step) false time label angle
    have curveEq (step : ℝ) : curve step = (timeAt param time, rotate rot (rotate (turning step) (insertMeridian value))) := by
      change (timeAt param time,rotate (rot * turning step) (insertMeridian value)) = _
      rw [rotate_product]
    have initial : curve 0 = pos := by rw [curveEq,start]; rfl
    have jet : HasDerivAt curve (0,rotate rot (coeff • off pole)) 0 := by
      rw [funext curveEq]
      exact (hasDerivAt_const 0 _).prodMk ((rotate rot).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 motion)
    have result := tests initial jet (.of_forall fun step => ⟨time,radial,label,valid,angle,bound,_,rfl⟩)
    change error.1 * 0 + ⟪error.2, rotate rot (coeff • off pole)⟫_ℝ = 0 at result
    rw [mul_zero,zero_add,map_smul,real_inner_smul_right,mul_eq_zero] at result
    have eqn := (rotate rot).inner_map_map ((rotate rot).symm error.2) (off pole)
    rw [LinearIsometryEquiv.apply_symm_apply] at eqn
    exact eqn ▸ (result.resolve_left nonzero)
  have normalZero : ⟪error.2,embed normal⟫_ℝ = 0 := by
    have jet : HasDerivAt (chart time label) (0,embed normal) angle := (hasDerivAt_const _ _).prodMk
      (embed.hasFDerivAt.comp_hasDerivAt angle (((Real.hasDerivAt_cos angle).smul_const (points time label)).add
        ((Real.hasDerivAt_sin angle).smul_const (sliceNormal points time label))))
    have near : ∀ᶠ arg in 𝓝 angle, |arg| < 1/2^22 := continuous_abs.continuousAt.eventually_lt continuousAt_const bound
    simpa only [pairing,mul_zero,zero_add] using tests rfl jet
      (near.mono fun arg small => ⟨time,radial,label,valid,arg,small,rot,rfl⟩)
  have alongZero : ⟪error.2,embed along⟫_ℝ = 0 := by
    have jet : HasDerivAt (fun arg => chart time arg angle) (0,embed (width • along)) label :=
      (hasDerivAt_const _ _).prodMk (embed.hasFDerivAt.comp_hasDerivAt label angular)
    have near : ∀ᶠ arg in 𝓝 label, arg ∈ Ioo (0:ℝ) (Real.pi/6) := isOpen_Ioo.mem_nhds valid
    have result := tests rfl jet (near.mono fun arg mem => ⟨time,radial,arg,mem,angle,bound,rot,rfl⟩)
    simpa only [pairing,mul_zero,zero_add,map_smul,real_inner_smul_right,mul_eq_zero,widthNe,false_or] using result
  have unitHere : ‖pos.2‖ = 1 := unit _ ⟨time,radial,label,valid,angle,bound,rot,rfl⟩
  have normEq := CoreSlabRegularProjection.angular_component (error := error) frame (angle := angle)
    orbitZero (grad_mem unitHere field) normalZero
  have angularZero : error.2 = 0 := by
    change ‖error.2‖ ^ 2 = ⟪error.2,embed along⟫_ℝ ^ 2 at normEq
    rw [alongZero] at normEq
    exact norm_eq_zero.mp (by nlinarith only [normEq])
  let rate := timeRate param time
  have ratePos : 0 < rate := by dsimp [rate,timeRate]; positivity
  have jet : HasDerivAt (fun arg => chart arg label angle)
      (rate⁻¹,embed (rate⁻¹ • (sl.speed • normal + slideAt points param time label angle • along))) time :=
    (time_derivative positive time).prodMk (embed.hasFDerivAt.comp_hasDerivAt time (radial_derivative frame positive angle))
  have near := Real.continuous_exp.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds radial)
  have result := tests rfl jet (near.mono fun arg mem => ⟨arg,mem,label,valid,angle,bound,rot,rfl⟩)
  simp only [pairing,angularZero,inner_zero_left,add_zero,mul_eq_zero,inv_eq_zero,ratePos.ne',or_false] at result
  rw [← dot_grad reg tangential]
  change pairing error vec = 0
  simp [pairing,result,angularZero]

end Cartan.SlabRegularRayDifferential
