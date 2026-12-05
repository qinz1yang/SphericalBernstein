import Cartan.Lib.FoldedSignedTraceRayGradient
import Cartan.Lib.SlabPresentedMeridianEntries

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace

namespace Cartan.FoldedSignedTraceMeridianEntries

open AngularCylinder FoldedSharpLevelCoordinates PresentedSlabRayFrame FoldedContactGram FoldedCoreSlab
open CoreSlabMeridianRates FoldedChamberHessianFiber FoldedSignedTraceRayGradient FoldedSignedTraceRegularFrame

private theorem components {curve : ℝ → Point 6} {pos velocity : Point 6} {arg : ℝ}
    {field : Point 6 → Point 6} (diff : DifferentiableAt ℝ field pos)
    (motion : HasDerivAt curve velocity arg) (start : curve arg = pos) :
    HasDerivAt (fun step => (field (curve step)).1) (fderiv ℝ field pos velocity).1 arg ∧
      HasDerivAt (fun step => (field (curve step)).2) (fderiv ℝ field pos velocity).2 arg := by
  subst pos
  have jet := diff.hasFDerivAt.comp_hasDerivAt arg motion
  exact ⟨(ContinuousLinearMap.fst ℝ ℝ (Vec 6)).hasFDerivAt.comp_hasDerivAt arg jet,
    (ContinuousLinearMap.snd ℝ ℝ (Vec 6)).hasFDerivAt.comp_hasDerivAt arg jet⟩

set_option maxHeartbeats 2000000 in
theorem entries {sectionMap : Field (Vec 4)} {height : Field ℝ} {graph : LevelGraph 6}
    {param sheet time label angle : ℝ} (model : Presentation param sectionMap height graph) (positive : 0 < param)
    (hs : IsSheet sheet) (frames : ∀ logq arg, arg ∈ FoldedSignedTraceRegularFrame.interior →
      Frame (Folded.sectionSlice sectionMap) param logq arg)
    (valid : label ∈ FoldedSignedTraceRegularFrame.interior) (small : |angle| < 1/2^22) (rot : FoldedBindingDisk.Rotation)
    (st : stretchAt (Folded.sectionSlice sectionMap) param time label angle 0 ≠ 0) :
    let points := Folded.sectionSlice sectionMap
    let sl := measureSlice points param time label
    let pos := signedSite points param sheet time label angle rot
    let normal := unitRay points time label angle rot
    let differential := fderiv ℝ (grad graph.distance) pos
    let angular : Point 6 := (0,along points time label rot)
    let temporal : Point 6 := (1,(sheet * sl.speed) • normal)
    pairing (differential angular) angular = -(Real.sin angle + sl.curv 0 * Real.cos angle) /
      stretchAt points param time label angle 0 ∧
    pairing (differential temporal) temporal = -SlabPresentedMeridianEntries.speedTime points param time label +
      slideAt points param time label angle * (dataAt points param time label).gradient /
        stretchAt points param time label angle 0 := by
  let points := Folded.sectionSlice sectionMap
  let sl := measureSlice points param time label
  let pos := signedSite points param sheet time label angle rot
  let tangent := along points time label rot
  let normal := unitRay points time label angle rot
  let differential := fderiv ℝ (grad graph.distance) pos
  let angular : Point 6 := (0,tangent)
  let temporal : Point 6 := (sheet,sl.speed • normal)
  let stretch := stretchAt points param time label angle 0
  let slide := slideAt points param time label angle
  let width := sl.length * stretch
  let rate := timeRate param time
  let liftMap := place rot
  let numerator := Real.sin angle + sl.curv 0 * Real.cos angle
  let gradZ := (dataAt points param time label).gradient
  let speedZ := fun arg => (measureSlice points param time arg).speed
  let speedX := fun arg => (measureSlice points param arg label).speed
  have frame := frames time label valid
  have inside : label ∈ SharpContinuation.labels := Ioo_subset_Icc_self valid
  have facts := ray_facts model positive hs time inside small rot
  have gradDiff : DifferentiableAt ℝ (grad graph.distance) pos :=
    (gradSmoothAt (graph.smooth_distance.contDiffAt (graph.tube_open.mem_nhds facts.1))).differentiableAt (by simp)
  have gradAt := signed_gradient model positive hs frame inside small rot
  obtain ⟨_,_,_,tn,tt⟩ := placed_frame frame angle rot
  have ratePos : 0 < rate := by dsimp [rate,timeRate]; positivity
  have stretchNe : stretch ≠ 0 := st
  have lengthNe : sl.length ≠ 0 := frame.positive.ne'
  have widthNe : width ≠ 0 := mul_ne_zero lengthNe st
  have zJet : HasDerivAt (fun arg => signedSite points param sheet time arg angle rot) (width • angular) label := by
    have hd := liftMap.hasFDerivAt.comp_hasDerivAt label (angular_derivative frame angle)
    change HasDerivAt _ (liftMap (width • FoldedContactGram.tangent points time label)) _ at hd
    rw [map_smul] at hd
    have raw : HasDerivAt (fun arg => signedSite points param sheet time arg angle rot) (0,width • tangent) label :=
      (hasDerivAt_const label (sheet * timeAt param time)).prodMk hd
    exact raw.congr_deriv (by simp [angular])
  have xJet : HasDerivAt (fun arg => signedSite points param sheet arg label angle rot)
      (rate⁻¹ • (temporal + slide • angular)) time := by
    have raw : HasDerivAt (fun arg => signedSite points param sheet arg label angle rot)
        (sheet * rate⁻¹,rate⁻¹ • (sl.speed • normal + slide • tangent)) time := radial_motion frame positive sheet angle rot
    exact raw.congr_deriv (by simp [angular,temporal,mul_comm])
  have zData := components gradDiff zJet rfl
  have xData := components gradDiff xJet rfl
  have nearZ : ∀ᶠ arg in 𝓝 label, arg ∈ FoldedSignedTraceRegularFrame.interior := isOpen_Ioo.mem_nhds valid
  have zGerm := nearZ.mono fun arg hz => signed_gradient model positive hs (frames time arg hz) (Ioo_subset_Icc_self hz) small rot
  have xGerm (arg : ℝ) := signed_gradient model positive hs (frames arg label valid) inside small rot
  have zSame : (fun arg => (grad graph.distance (signedSite points param sheet time arg angle rot)).1) =ᶠ[𝓝 label]
      fun arg => -(sheet * speedZ arg) := zGerm.mono fun _ eqn => congrArg Prod.fst eqn
  have xSame : (fun arg => (grad graph.distance (signedSite points param sheet arg label angle rot)).1) =ᶠ[𝓝 time]
      fun arg => -(sheet * speedX arg) := Eventually.of_forall fun arg => congrArg Prod.fst (xGerm arg)
  have zFirst := zData.1.deriv.symm.trans zSame.deriv_eq
  have xFirst := xData.1.deriv.symm.trans xSame.deriv_eq
  change (differential (width • angular)).1 = deriv (-(fun arg => sheet * speedZ arg)) label at zFirst
  change (differential (rate⁻¹ • (temporal + slide • angular))).1 = deriv (-(fun arg => sheet * speedX arg)) time at xFirst
  rw [deriv.neg,deriv_const_mul_field,map_smul] at zFirst
  rw [deriv.neg,deriv_const_mul_field,map_smul,map_add,map_smul] at xFirst
  have zFst : (differential angular).1 = -(sheet * gradZ) / stretch := by
    change width * (differential angular).1 = -(sheet * deriv speedZ label) at zFirst
    change (differential angular).1 = -(sheet * (deriv speedZ label / sl.length)) / stretch
    field_simp [lengthNe,stretchNe]
    dsimp only [width] at zFirst
    linear_combination zFirst
  have zNormal : HasDerivAt (fun arg => unitRay points time arg angle rot)
      ((-numerator * sl.length) • tangent) label := by
    have pd := (frame.positionDiff.comp (f := fun arg : ℝ => (time,arg)) label (by fun_prop)).hasDerivAt
    have nd := (frame.normalDiff.comp (f := fun arg : ℝ => (time,arg)) label (by fun_prop)).hasDerivAt
    change HasDerivAt (points time) (derivAxis 1 points time label) label at pd
    change HasDerivAt (sliceNormal points time) (derivAxis 1 (sliceNormal points) time label) label at nd
    have ndir := (pd.const_smul (-Real.sin angle)).add (nd.const_smul (Real.cos angle))
    have zd : HasDerivAt (fun arg => FoldedContactGram.ray points time arg angle)
        ((-numerator * sl.length) • FoldedContactGram.tangent points time label) label := by
      apply ndir.congr_deriv
      rw [frame.angularPoint,frame.angularNormal]
      dsimp only [numerator,sl]; module
    have hd := liftMap.hasFDerivAt.comp_hasDerivAt label zd
    rw [map_smul] at hd; exact hd
  have zAngular := zData.2.unique (zNormal.congr_of_eventuallyEq (zGerm.mono fun _ eqn => congrArg Prod.snd eqn))
  change (differential (width • angular)).2 = _ at zAngular
  rw [map_smul] at zAngular
  have zSnd : (differential angular).2 = (-numerator / stretch) • tangent := by
    apply smul_right_injective (M := Vec 6) widthNe
    change width • (differential angular).2 = _ at zAngular
    change width • (differential angular).2 = width • ((-numerator / stretch) • tangent)
    rw [zAngular,smul_smul]
    congr 1; dsimp only [width]; field_simp [stretchNe]
  have movingUnit (arg : ℝ) : ‖(grad graph.distance (signedSite points param sheet arg label angle rot)).2‖ = 1 := by
    have read := ray_facts model positive hs arg inside small rot
    exact graph.angular_unit _ read.1 read.2.1
  have constantNorm : (fun arg => ‖(grad graph.distance (signedSite points param sheet arg label angle rot)).2‖ ^ 2) =ᶠ[𝓝 time] fun _ => (1:ℝ) :=
    Eventually.of_forall fun arg => by simpa only [movingUnit,one_pow]
  have normRate := xData.2.norm_sq.unique ((hasDerivAt_const time (1:ℝ)).congr_of_eventuallyEq constantNorm)
  have xOrth : ⟪(differential (rate⁻¹ • (temporal + slide • angular))).2,(grad graph.distance pos).2⟫_ℝ = 0 := by
    change 2 * ⟪(grad graph.distance pos).2,(differential (rate⁻¹ • (temporal + slide • angular))).2⟫_ℝ = 0 at normRate
    rw [real_inner_comm]; linarith only [normRate]
  rw [show (grad graph.distance pos).2 = normal from congrArg Prod.snd gradAt,map_smul,map_add,map_smul] at xOrth
  change ⟪rate⁻¹ • ((differential temporal).2 + slide • (differential angular).2),normal⟫_ℝ = 0 at xOrth
  rw [zSnd,real_inner_smul_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,
    show ⟪tangent,normal⟫_ℝ = 0 from tn,mul_zero,mul_zero,add_zero] at xOrth
  have temporalOrth := (mul_eq_zero.mp xOrth).resolve_left (inv_ne_zero ratePos.ne')
  change rate⁻¹ * ((differential temporal).1 + slide * (differential angular).1) = -(sheet * deriv speedX time) at xFirst
  rw [zFst] at xFirst
  have xValue : (differential temporal).1 = sheet * (-(rate * deriv speedX time) + slide * gradZ / stretch) := by
    field_simp [ratePos.ne',stretchNe] at xFirst ⊢
    linear_combination xFirst
  have adapt : ((1,(sheet * sl.speed) • normal) : Point 6) = sheet • temporal := by
    rcases hs with he | he <;> simp [temporal,he]
  constructor
  · change (differential angular).1 * 0 + ⟪(differential angular).2,tangent⟫_ℝ = -numerator / stretch
    rw [zSnd,real_inner_smul_left,show ⟪tangent,tangent⟫_ℝ = 1 from tt,mul_zero,zero_add,mul_one]
  · change pairing (differential (1,(sheet * sl.speed) • normal)) (1,(sheet * sl.speed) • normal) = _
    rw [adapt,map_smul,dot_smul_left,dot_smul_right]
    change sheet * (sheet * ((differential temporal).1 * sheet + ⟪(differential temporal).2,sl.speed • normal⟫_ℝ)) = _
    rw [real_inner_smul_right,temporalOrth,mul_zero,add_zero,xValue]
    change _ = -(rate * deriv speedX time) + slide * gradZ / stretch
    rcases hs with he | he <;> rw [he] <;> ring

end Cartan.FoldedSignedTraceMeridianEntries
