import Cartan.Lib.PresentedSlabRayFrame

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace

namespace Cartan.SlabPresentedMeridianEntries

open AngularCylinder PresentedSlabRayFrame FoldedContactGram FoldedCoreSlab
open CoreSlabMeridianRates FoldedChamberHessianFiber

private theorem components {size : ℕ} {curve : ℝ → Point size} {pos velocity : Point size} {arg : ℝ}
    {field : Point size → Point size} (diff : DifferentiableAt ℝ field pos)
    (motion : HasDerivAt curve velocity arg) (start : curve arg = pos) :
    HasDerivAt (fun step => (field (curve step)).1) (fderiv ℝ field pos velocity).1 arg ∧
      HasDerivAt (fun step => (field (curve step)).2) (fderiv ℝ field pos velocity).2 arg := by
  subst pos
  have jet := diff.hasFDerivAt.comp_hasDerivAt arg motion
  exact ⟨(ContinuousLinearMap.fst ℝ ℝ (Vec size)).hasFDerivAt.comp_hasDerivAt arg jet,
    (ContinuousLinearMap.snd ℝ ℝ (Vec size)).hasFDerivAt.comp_hasDerivAt arg jet⟩

private theorem unit_rate {vec : ℝ → Vec 6} {rate : Vec 6} {arg : ℝ} (jet : HasDerivAt vec rate arg)
    (unit : ∀ᶠ step in 𝓝 arg, ‖vec step‖ = 1) : ⟪rate,vec arg⟫_ℝ = 0 := by
  have eqn : (fun step => ⟪vec step,vec step⟫_ℝ) =ᶠ[𝓝 arg] fun _ => (1:ℝ) :=
    unit.mono fun step hs => by simp [hs]
  have zero := (jet.inner ℝ jet).unique ((hasDerivAt_const arg (1:ℝ)).congr_of_eventuallyEq eqn)
  linarith only [zero,real_inner_comm rate (vec arg)]

abbrev speedTime (points : Field (Vec 3)) (param time label : ℝ) :=
  timeRate param time * deriv (fun arg => (measureSlice points param arg label).speed) time

set_option maxHeartbeats 1800000 in
theorem meridian_entries {sectionMap : Field (Vec 4)} {height : Field ℝ} {graph : LevelGraph 6}
    {param time label angle : ℝ} (model : Presents param sectionMap height graph) (positive : 0 < param)
    (regular : Regular (Folded.sectionSlice sectionMap)) (radial : Real.exp time ∈ Ioo (1/4 : ℝ) 13)
    (valid : label ∈ Ioo (0 : ℝ) (Real.pi/6)) (small : |angle| < 1/2^22) (rot : FoldedBindingDisk.Rotation)
    (st : stretchAt (Folded.sectionSlice sectionMap) param time label angle 0 ≠ 0) :
    let points := Folded.sectionSlice sectionMap
    let sl := measureSlice points param time label
    let pos := site points param time label angle rot
    let tangent := along points time label rot
    let normal := unitRay points time label angle rot
    let differential := fderiv ℝ (grad graph.distance) pos
    let angular : Point 6 := (0,tangent)
    let temporal : Point 6 := (1,sl.speed • normal)
    pairing (differential angular) angular = -(Real.sin angle + sl.curv 0 * Real.cos angle) /
      stretchAt points param time label angle 0 ∧
    pairing (differential temporal) temporal = -speedTime points param time label +
      slideAt points param time label angle * (dataAt points param time label).gradient /
        stretchAt points param time label angle 0 := by
  let points := Folded.sectionSlice sectionMap
  let sl := measureSlice points param time label
  let pos := site points param time label angle rot
  let tangent := along points time label rot
  let normal := unitRay points time label angle rot
  let differential := fderiv ℝ (grad graph.distance) pos
  let angular : Point 6 := (0,tangent)
  let temporal : Point 6 := (1,sl.speed • normal)
  let stretch := stretchAt points param time label angle 0
  let slide := slideAt points param time label angle
  let width := sl.length * stretch
  let rate := timeRate param time
  let liftMap := place rot
  let numerator := Real.sin angle + sl.curv 0 * Real.cos angle
  let gradZ := (dataAt points param time label).gradient
  let speedZ := fun arg => (measureSlice points param time arg).speed
  let speedX := fun arg => (measureSlice points param arg label).speed
  have frame := regular_frame regular param time valid
  have facts := ray_values model radial valid small rot
  have gradDiff : DifferentiableAt ℝ (grad graph.distance) pos :=
    (gradSmoothAt (graph.smooth_distance.contDiffAt (graph.tube_open.mem_nhds facts.1))).differentiableAt (by simp)
  have gradAt := distance_gradient model positive regular radial valid small rot
  obtain ⟨_,_,_,tn,tt⟩ := placed_frame frame angle rot
  have ratePos : 0 < rate := by dsimp [rate,timeRate]; positivity
  have stretchNe : stretch ≠ 0 := st
  have lengthNe : sl.length ≠ 0 := frame.positive.ne'
  have widthNe : width ≠ 0 := mul_ne_zero frame.positive.ne' st
  have zJet : HasDerivAt (fun arg => site points param time arg angle rot) (width • angular) label := by
    have hd := liftMap.hasFDerivAt.comp_hasDerivAt label (angular_derivative frame angle)
    change HasDerivAt _ (liftMap (width • FoldedContactGram.tangent points time label)) _ at hd
    rw [map_smul] at hd
    have raw : HasDerivAt (fun arg => site points param time arg angle rot) (0,width • tangent) label :=
      (hasDerivAt_const label (timeAt param time)).prodMk hd
    exact raw.congr_deriv (by simp [angular])
  have xJet : HasDerivAt (fun arg => site points param arg label angle rot)
      (rate⁻¹ • (temporal + slide • angular)) time := by
    have hd := liftMap.hasFDerivAt.comp_hasDerivAt time (radial_derivative frame positive angle)
    change HasDerivAt _ (liftMap (rate⁻¹ • (sl.speed • FoldedContactGram.ray points time label angle +
      slide • FoldedContactGram.tangent points time label))) time at hd
    rw [map_smul,map_add,map_smul,map_smul] at hd
    have raw : HasDerivAt (fun arg => site points param arg label angle rot)
        (rate⁻¹,rate⁻¹ • (sl.speed • normal + slide • tangent)) time := (time_derivative positive time).prodMk hd
    exact raw.congr_deriv (by simp [angular,temporal])
  have zData := components gradDiff zJet rfl
  have xData := components gradDiff xJet rfl
  have nearZ : ∀ᶠ arg in 𝓝 label, arg ∈ Ioo (0:ℝ) (Real.pi/6) := isOpen_Ioo.mem_nhds valid
  have nearX := Real.continuous_exp.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds radial)
  have zGerm := nearZ.mono fun arg hz => distance_gradient model positive regular radial hz small rot
  have xGerm := nearX.mono fun arg hx => distance_gradient model positive regular hx valid small rot
  have zSame : (fun arg => (grad graph.distance (site points param time arg angle rot)).1) =ᶠ[𝓝 label]
      fun arg => -(speedZ arg) := zGerm.mono fun _ eqn => congrArg Prod.fst eqn
  have xSame : (fun arg => (grad graph.distance (site points param arg label angle rot)).1) =ᶠ[𝓝 time]
      fun arg => -(speedX arg) := xGerm.mono fun _ eqn => congrArg Prod.fst eqn
  have zFirst := zData.1.deriv.symm.trans zSame.deriv_eq
  have xFirst := xData.1.deriv.symm.trans xSame.deriv_eq
  change (differential (width • angular)).1 = deriv (-speedZ) label at zFirst
  change (differential (rate⁻¹ • (temporal + slide • angular))).1 = deriv (-speedX) time at xFirst
  rw [deriv.neg,map_smul] at zFirst
  rw [deriv.neg,map_smul,map_add,map_smul] at xFirst
  have zFst : (differential angular).1 = -gradZ / stretch := by
    change width * (differential angular).1 = -(deriv speedZ label) at zFirst
    change (differential angular).1 = -(deriv speedZ label / sl.length) / stretch
    rw [← neg_div,div_div,eq_div_iff (mul_ne_zero lengthNe stretchNe)]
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
  have movingUnit : ∀ᶠ arg in 𝓝 time, ‖(grad graph.distance (site points param arg label angle rot)).2‖ = 1 := by
    filter_upwards [nearX] with arg hx
    have rayFacts := ray_values model hx valid small rot
    exact graph.angular_unit _ rayFacts.1 rayFacts.2.1
  have xOrth := unit_rate xData.2 movingUnit
  change ⟪(differential (rate⁻¹ • (temporal + slide • angular))).2,(grad graph.distance pos).2⟫_ℝ = 0 at xOrth
  rw [show (grad graph.distance pos).2 = normal from congrArg Prod.snd gradAt,map_smul,map_add,map_smul] at xOrth
  change ⟪rate⁻¹ • ((differential temporal).2 + slide • (differential angular).2),normal⟫_ℝ = 0 at xOrth
  rw [zSnd,real_inner_smul_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,
    show ⟪tangent,normal⟫_ℝ = 0 from tn,mul_zero,mul_zero,add_zero] at xOrth
  have temporalOrth := (mul_eq_zero.mp xOrth).resolve_left (inv_ne_zero ratePos.ne')
  change rate⁻¹ * ((differential temporal).1 + slide * (differential angular).1) = -deriv speedX time at xFirst
  rw [zFst] at xFirst
  have xValue : (differential temporal).1 = -(rate * deriv speedX time) + slide * gradZ / stretch := by
    field_simp [ratePos.ne',stretchNe] at xFirst ⊢
    linear_combination xFirst
  constructor
  · change (differential angular).1 * 0 + ⟪(differential angular).2,tangent⟫_ℝ = -numerator / stretch
    rw [zSnd,real_inner_smul_left,show ⟪tangent,tangent⟫_ℝ = 1 from tt,mul_zero,zero_add,mul_one]
  · change (differential temporal).1 * 1 + ⟪(differential temporal).2,sl.speed • normal⟫_ℝ = _
    rw [real_inner_smul_right,temporalOrth,mul_zero,add_zero,mul_one]; exact xValue

end Cartan.SlabPresentedMeridianEntries
