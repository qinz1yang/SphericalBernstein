import Cartan.Lib.SlabReaderPrincipalFrame
import Cartan.Lib.FoldedLevelRayCalculus
import Cartan.Lib.FoldedPhysicalParallelCoordinates

noncomputable section

open Set Filter Topology Real
open scoped ContDiff InnerProductSpace

namespace Cartan.SharpLevelSignedRayJets

open AngularCylinder FoldedContactGram FoldedCoreSlab PresentedSlabRayFrame
open SlabPrincipalOrbitRates CoreSlabMeridianRates SlabPresentedOrbitEntries

abbrev Rotation := FoldedBindingDisk.Rotation
abbrev chamber := Ioo (-(π / 6)) (π / 6)
abbrev narrow (angle : ℝ) := |angle| < 1 / 2 ^ 22

abbrev sample (points : Field (Vec 3)) (param sign logq label angle : ℝ) (rot : Rotation) : Point 6 :=
  (sign * timeAt param logq, place rot (parallelSlice points logq label angle))

structure Reads (points : Field (Vec 3)) (param sign : ℝ) (field : Point 6 → ℝ) : Prop where
  atRay : ∀ logq label, label ∈ chamber → ∀ angle, narrow angle → ∀ rot,
    let pos := sample points param sign logq label angle rot
    ContDiffAt ℝ ∞ field pos ∧ ‖(grad field pos).2‖ = 1 ∧ field pos = angle

structure Geometry (points : Field (Vec 3)) (param : ℝ) : Prop where
  frame : ∀ logq label, label ∈ chamber → Frame points param logq label
  stretches : ∀ logq label, label ∈ chamber → ∀ angle, narrow angle → ∀ index,
    stretchAt points param logq label angle index ≠ 0
  gaps : ∀ logq label, label ∈ chamber → ∀ angle, narrow angle → ∀ pole,
    sliceGap (parallelSlice points logq label angle) pole ≠ 0

variable {points : Field (Vec 3)} {param sign logq label angle : ℝ} {field : Point 6 → ℝ}

theorem gradient_at (reads : Reads points param sign field) (geometry : Geometry points param)
    (positive : 0 < param) (signSq : sign ^ 2 = 1) (valid : label ∈ chamber)
    (small : narrow angle) (rot : Rotation) :
    grad field (sample points param sign logq label angle rot) =
      (-sign * (measureSlice points param logq label).speed, unitRay points logq label angle rot) := by
  let pos := sample points param sign logq label angle rot
  let normal := unitRay points logq label angle rot
  let tangent := along points logq label rot
  let sl := measureSlice points param logq label
  let slide := slideAt points param logq label angle
  let rate := timeRate param logq
  have frame := geometry.frame logq label valid
  obtain ⟨nn,pn,pt,tn,_⟩ := placed_frame frame angle rot
  obtain ⟨smooth,unit,_⟩ := reads.atRay logq label valid angle small rot
  have diff : DifferentiableAt ℝ field pos := smooth.differentiableAt (by simp)
  have rayJet : HasDerivAt (fun height => sample points param sign logq label height rot) (0,normal) angle :=
    (hasDerivAt_const _ _).prodMk ((place rot).hasFDerivAt.comp_hasDerivAt angle
      (FoldedLevelRayCalculus.amplitude_rate points logq label angle))
  have near : ∀ᶠ height in 𝓝 angle, narrow height := continuous_abs.continuousAt.eventually_lt continuousAt_const small
  have eqn : (fun height => field (sample points param sign logq label height rot)) =ᶠ[𝓝 angle] id :=
    near.mono fun height inside => (reads.atRay logq label valid height inside rot).2.2
  have test := (diff.hasFDerivAt.comp_hasDerivAt angle rayJet).unique ((hasDerivAt_id angle).congr_of_eventuallyEq eqn)
  change fderiv ℝ field pos (0,normal) = 1 at test
  rw [← pairing_grad_apply diff _ pn] at test
  have ip : ⟪(grad field pos).2,normal⟫_ℝ = 1 := by simpa only [pairing,mul_zero,zero_add] using test
  have gn : (grad field pos).2 = normal := by
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    simp only [inner_sub_left,inner_sub_right,ip,(real_inner_comm ..).trans ip,
      show ⟪normal,normal⟫_ℝ = 1 from nn,real_inner_self_eq_norm_sq,show ‖(grad field pos).2‖ = 1 from unit,
      one_pow,sub_self]
  have jet : HasDerivAt (fun radial => sample points param sign radial label angle rot)
      (sign * rate⁻¹,rate⁻¹ • (sl.speed • normal + slide • tangent)) logq := by
    have hd := (place rot).hasFDerivAt.comp_hasDerivAt logq (radial_derivative frame positive angle)
    rw [map_smul,map_add,map_smul,map_smul] at hd
    exact ((time_derivative positive logq).const_mul sign).prodMk hd
  have fixed : (fun radial => field (sample points param sign radial label angle rot)) =ᶠ[𝓝 logq] fun _ => angle :=
    .of_forall fun radial => (reads.atRay radial label valid angle small rot).2.2
  have timeTest := (diff.hasFDerivAt.comp_hasDerivAt logq jet).unique
    ((hasDerivAt_const logq angle).congr_of_eventuallyEq fixed)
  let velocity : Point 6 := (sign * rate⁻¹, rate⁻¹ • (sl.speed • normal + slide • tangent))
  have orth : ⟪pos.2,velocity.2⟫_ℝ = 0 := by
    simp only [velocity,real_inner_smul_right,inner_add_right,show ⟪pos.2,normal⟫_ℝ = 0 from pn,
      show ⟪pos.2,tangent⟫_ℝ = 0 from (real_inner_comm ..).trans pt,mul_zero,add_zero]
  change fderiv ℝ field pos velocity = 0 at timeTest
  rw [← pairing_grad_apply diff velocity orth] at timeTest
  simp only [pairing,velocity,gn,inner_add_right,real_inner_smul_right,
    show ⟪normal,normal⟫_ℝ = 1 from nn,show ⟪normal,tangent⟫_ℝ = 0 from (real_inner_comm ..).trans tn,
    mul_one,mul_zero,add_zero] at timeTest
  have rp : 0 < rate := by dsimp [rate,timeRate]; positivity
  field_simp [rp.ne'] at timeTest
  apply Prod.ext _ gn
  change (grad field pos).1 = -sign * sl.speed
  linear_combination sign * timeTest - (grad field pos).1 * signSq

abbrev curvatureAt (points : Field (Vec 3)) (param logq label angle : ℝ) (index : Fin 4) :=
  (sin angle + (measureSlice points param logq label).curv index * cos angle) /
    stretchAt points param logq label angle index

abbrev speedEntry (points : Field (Vec 3)) (param sign logq label angle : ℝ) :=
  -sign * (FoldedChamberHessianFiber.dataAt points param logq label).gradient /
    stretchAt points param logq label angle 0

theorem meridian_jet (reads : Reads points param sign field) (geometry : Geometry points param)
    (positive : 0 < param) (signSq : sign ^ 2 = 1) (valid : label ∈ chamber)
    (small : narrow angle) (rot : Rotation) :
    fderiv ℝ (grad field) (sample points param sign logq label angle rot) (0,along points logq label rot) =
      (speedEntry points param sign logq label angle,
        -curvatureAt points param logq label angle 0 • along points logq label rot) := by
  let pos := sample points param sign logq label angle rot
  let sl := measureSlice points param logq label
  let tangent := along points logq label rot
  let stretch := stretchAt points param logq label angle 0
  let width := sl.length * stretch
  let numerator := sin angle + sl.curv 0 * cos angle
  let angular : Point 6 := (0,tangent)
  let diff := fderiv ℝ (grad field) pos
  let curve := fun arg => sample points param sign logq arg angle rot
  let speedZ := fun arg => (measureSlice points param logq arg).speed
  have frame := geometry.frame logq label valid
  have st : stretch ≠ 0 := geometry.stretches logq label valid angle small 0
  have widthNe : width ≠ 0 := mul_ne_zero frame.positive.ne' st
  have motion : HasDerivAt curve (width • angular) label := by
    have hd := (place rot).hasFDerivAt.comp_hasDerivAt label (angular_derivative frame angle)
    rw [map_smul] at hd
    exact ((hasDerivAt_const label (sign * timeAt param logq)).prodMk hd).congr_deriv (by simp [angular,width,sl,stretch,tangent])
  have smooth := gradSmoothAt (reads.atRay logq label valid angle small rot).1
  have jet := (smooth.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt label motion
  have nearLabel : ∀ᶠ arg in 𝓝 label, arg ∈ chamber := isOpen_Ioo.mem_nhds valid
  have germ := nearLabel.mono fun arg inside =>
    gradient_at (logq := logq) reads geometry positive signSq inside small rot
  have fstJet := (ContinuousLinearMap.fst ℝ ℝ (Vec 6)).hasFDerivAt.comp_hasDerivAt label jet
  have sndJet := (ContinuousLinearMap.snd ℝ ℝ (Vec 6)).hasFDerivAt.comp_hasDerivAt label jet
  have fstEq : (fun arg => (grad field (curve arg)).1) =ᶠ[𝓝 label] fun arg => -sign * speedZ arg :=
    germ.mono fun _ eqn => congrArg Prod.fst eqn
  have speedLaw := fstJet.deriv.symm.trans fstEq.deriv_eq
  change (diff (width • angular)).1 = deriv (fun arg => -sign * speedZ arg) label at speedLaw
  rw [deriv_const_mul_field,map_smul] at speedLaw
  have normalJet : HasDerivAt (fun arg => unitRay points logq arg angle rot) ((-numerator * sl.length) • tangent) label := by
    have pd := (frame.positionDiff.comp (f := fun arg : ℝ => (logq,arg)) label (by fun_prop)).hasDerivAt
    have nd := (frame.normalDiff.comp (f := fun arg : ℝ => (logq,arg)) label (by fun_prop)).hasDerivAt
    change HasDerivAt (points logq) (derivAxis 1 points logq label) label at pd
    change HasDerivAt (sliceNormal points logq) (derivAxis 1 (sliceNormal points) logq label) label at nd
    have paired := (pd.const_smul (-sin angle)).add (nd.const_smul (cos angle))
    have placed := (place rot).hasFDerivAt.comp_hasDerivAt label paired
    apply placed.congr_deriv
    rw [frame.angularPoint,frame.angularNormal,map_add,map_smul,map_smul,map_smul,map_smul]
    dsimp only [numerator,tangent,sl,along]
    rw [smul_smul,smul_smul,← add_smul]
    congr 1
    ring
  have sndEq : (fun arg => (grad field (curve arg)).2) =ᶠ[𝓝 label] fun arg => unitRay points logq arg angle rot :=
    germ.mono fun _ eqn => congrArg Prod.snd eqn
  have shapeLaw := sndJet.unique (normalJet.congr_of_eventuallyEq sndEq)
  change (diff (width • angular)).2 = (-numerator * sl.length) • tangent at shapeLaw
  rw [map_smul] at shapeLaw
  apply Prod.ext
  · change (diff angular).1 = -sign * (deriv speedZ label / sl.length) / stretch
    change width * (diff angular).1 = _ at speedLaw
    rw [← mul_div_assoc,div_div,eq_div_iff (mul_ne_zero frame.positive.ne' st)]
    dsimp only [width] at speedLaw
    linear_combination speedLaw
  · change (diff angular).2 = -(numerator / stretch) • tangent
    apply (smul_right_injective (Vec 6) widthNe)
    change width • (diff angular).2 = width • (-(numerator / stretch) • tangent)
    change width • (diff angular).2 = _ at shapeLaw
    rw [shapeLaw,smul_smul]
    congr 1
    dsimp only [width]
    field_simp [st]

theorem orbit_jet (reads : Reads points param sign field) (geometry : Geometry points param)
    (positive : 0 < param) (signSq : sign ^ 2 = 1) (valid : label ∈ chamber)
    (small : narrow angle) (rot : Rotation) (pole : Fin 3) :
    let direction := CoreSlabOrbitCoordinates.rotate rot (CoreSlabOrbitCoordinates.off pole)
    fderiv ℝ (grad field) (sample points param sign logq label angle rot) (0,direction) =
      (0,-curvatureAt points param logq label angle pole.succ • direction) := by
  let pos := sample points param sign logq label angle rot
  let direction := CoreSlabOrbitCoordinates.rotate rot (CoreSlabOrbitCoordinates.off pole)
  let angular : Point 6 := (0,direction)
  let point := parallelSlice points logq label angle
  let normal := FoldedContactGram.ray points logq label angle
  let scale := orbitScale pole point
  let nscale := orbitScale pole normal
  let turn := fun arg => rot * FoldedEndpointRotationArcs.rotation pole arg
  let curve := fun arg => sample points param sign logq label angle (turn arg)
  let diff := fderiv ℝ (grad field) pos
  have start : curve 0 = pos := by dsimp only [curve,turn]; rw [rotation_start]
  have motion : HasDerivAt curve (scale • angular) 0 := by
    simpa only [angular,Prod.smul_mk,smul_zero] using
      (hasDerivAt_const (0:ℝ) (sign * timeAt param logq)).prodMk (placed_orbit_derivative rot pole point)
  have smooth := gradSmoothAt (reads.atRay logq label valid angle small rot).1
  have jet := (smooth.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 motion start.symm
  have eqn : (fun arg => grad field (curve arg)) =ᶠ[𝓝 0] fun arg =>
      (-sign * (measureSlice points param logq label).speed,place (turn arg) normal) :=
    .of_forall fun arg => gradient_at reads geometry positive signSq valid small (turn arg)
  have motionNormal := (hasDerivAt_const (0 : ℝ) (-sign * (measureSlice points param logq label).speed)).prodMk
    (placed_orbit_derivative rot pole normal)
  have result := jet.unique (motionNormal.congr_of_eventuallyEq eqn)
  have nz : scale ≠ 0 := scale_ne (geometry.gaps logq label valid angle small pole)
  have centerGap : sliceGap (points logq label) pole ≠ 0 := by
    simpa [parallelSlice] using geometry.gaps logq label valid 0 (by norm_num [narrow]) pole
  have fraction := parallel_scale_ratio (param := param) pole centerGap (geometry.stretches logq label valid angle small pole.succ)
  change nscale / scale = _ at fraction
  have coef : nscale = -curvatureAt points param logq label angle pole.succ * scale :=
    (div_eq_iff nz).mp (fraction.trans (by rw [neg_div]))
  change diff angular = _
  apply (smul_right_injective (Point 6) nz)
  change scale • diff angular = scale • ((0,-curvatureAt points param logq label angle pole.succ • direction) : Point 6)
  rw [← diff.map_smul]
  change diff (scale • angular) = (0,nscale • direction) at result
  rw [result]
  simp only [Prod.smul_mk,smul_zero,smul_smul,coef,mul_comm scale]

end Cartan.SharpLevelSignedRayJets
