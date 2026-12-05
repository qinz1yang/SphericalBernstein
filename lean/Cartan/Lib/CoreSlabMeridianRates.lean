import Cartan.Lib.FoldedCoreSlabModel
import Cartan.Lib.FoldedContactRegularFrame
import Cartan.Lib.FoldedContactBlockBudget
import Cartan.Lib.FoldedChamberHessianFiber
import Cartan.Lib.FoldedBufferedVolumeRatio

noncomputable section

open Filter Topology
open scoped InnerProductSpace

namespace Cartan.CoreSlabMeridianRates

open Folded FoldedCoreSlab FoldedContactGram FoldedChamberHessianFiber FoldedContactBlockBudget

theorem time_derivative {param : ℝ} (positive : 0 < param) (time : ℝ) :
    HasDerivAt (timeAt param) (timeRate param time)⁻¹ time := by
  let radius := Real.exp time
  have hr : 0 < radius := Real.exp_pos _
  have rate : timeRate param time = Real.sqrt (radius ^ 2 + param) / radius := by
    rw [timeRate,two_mul,Real.exp_add,← sq]
    change √(1 + param / radius ^ 2) = _
    rw [show 1 + param / radius ^ 2 = (radius ^ 2 + param) / radius ^ 2 by field_simp]
    rw [Real.sqrt_div (by positivity),Real.sqrt_sq hr.le]
  have deriv := (AngularCylinder.hasDerivAt_stripTime positive.le hr).comp time (Real.hasDerivAt_exp time)
  convert deriv using 1 <;> try rfl
  rw [rate,inv_div,one_div]; ring

abbrev stretchAt (points : Field (Vec 3)) (param time label angle : ℝ) (index : Fin 4) :=
  Real.cos angle - (measureSlice points param time label).curv index * Real.sin angle

theorem half_stretch {points : Field (Vec 3)} {param time label angle : ℝ}
    (budget : (dataAt points param time label).WithinBudget) (size : |angle| ≤ heightGate) (index : Fin 4) :
    1 / 2 ≤ stretchAt points param time label angle index := by
  let fiber := dataAt points param time label
  have term := Finset.single_le_sum (fun (idx : Fin 4) (_ : idx ∈ Finset.univ) => sq_nonneg (fiber.curv idx))
    (Finset.mem_univ index)
  have shape : |fiber.curv index| ≤ 6 := by
    have upper := term.trans budget.1
    exact (abs_le_of_sq_le_sq (by nlinarith only [upper]) (by norm_num : (0:ℝ) ≤ 6))
  exact le_trans (by norm_num [minStretch,heightGate] : (1/2:ℝ) ≤ minStretch 6) (stretch_bounds size shape).1

theorem distinct {points : Field (Vec 3)} {param time label angle : ℝ}
    (budget : (dataAt points param time label).WithinBudget) (size : |angle| ≤ heightGate)
    (positive : ∀ idx, 0 < sliceGap (points time label) idx) (index : Fin 3) :
    0 < sliceGap (parallelSlice points time label angle) index := by
  have stretch := half_stretch budget size index.succ
  have pos := positive index
  have hs : 0 < stretchAt points param time label angle index.succ := lt_of_lt_of_le (by norm_num) stretch
  convert mul_pos hs pos using 1
  rw [FoldedBufferedVolumeRatio.parallel_gap]
  change _ = (Real.cos angle - (-_ / _) * Real.sin angle) * _
  field_simp [pos.ne']; ring

theorem angular_derivative {points : Field (Vec 3)} {param time label : ℝ}
    (frame : Frame points param time label) (angle : ℝ) :
    HasDerivAt (fun arg => parallelSlice points time arg angle)
      (((measureSlice points param time label).length * stretchAt points param time label angle 0) •
        FoldedContactGram.tangent points time label) label := by
  have pd := (frame.positionDiff.comp (f := fun arg : ℝ => (time,arg)) label (by fun_prop)).hasDerivAt
  have nd := (frame.normalDiff.comp (f := fun arg : ℝ => (time,arg)) label (by fun_prop)).hasDerivAt
  change HasDerivAt (points time) (derivAxis 1 points time label) label at pd
  change HasDerivAt (sliceNormal points time) (derivAxis 1 (sliceNormal points) time label) label at nd
  convert (pd.const_smul (Real.cos angle)).add (nd.const_smul (Real.sin angle)) using 1 <;> try rfl
  rw [frame.angularPoint,frame.angularNormal]; unfold stretchAt; module

abbrev slideAt (points : Field (Vec 3)) (param time label angle : ℝ) :=
  let sl := measureSlice points param time label
  stretchAt points param time label angle 0 * sl.drift * sl.length -
    Real.sin angle * (dataAt points param time label).gradient

theorem radial_derivative {points : Field (Vec 3)} {param time label : ℝ}
    (frame : Frame points param time label) (positive : 0 < param) (angle : ℝ) :
    HasDerivAt (fun arg => parallelSlice points arg label angle)
      ((timeRate param time)⁻¹ • ((measureSlice points param time label).speed • FoldedContactGram.ray points time label angle +
        slideAt points param time label angle • FoldedContactGram.tangent points time label)) time := by
  let rate := timeRate param time
  have ratePos : 0 < rate := by dsimp [rate,timeRate]; positivity
  have pd := (frame.positionDiff.comp (f := fun arg : ℝ => (arg,label)) time (by fun_prop)).hasDerivAt
  have nd := (frame.normalDiff.comp (f := fun arg : ℝ => (arg,label)) time (by fun_prop)).hasDerivAt
  change HasDerivAt (fun arg => points arg label) (derivAxis 0 points time label) time at pd
  change HasDerivAt (fun arg => sliceNormal points arg label) (derivAxis 0 (sliceNormal points) time label) time at nd
  convert (pd.const_smul (Real.cos angle)).add (nd.const_smul (Real.sin angle)) using 1 <;> try rfl
  apply (smul_right_injective _ ratePos.ne')
  change rate • (rate⁻¹ • _) = rate • (_ + _)
  rw [smul_inv_smul₀ ratePos.ne',smul_add rate,smul_comm rate (Real.cos angle),smul_comm rate (Real.sin angle)]
  rw [show rate • derivAxis 0 points time label = _ from frame.timePoint,
    show rate • derivAxis 0 (sliceNormal points) time label = _ from frame.timeNormal]
  dsimp only [FoldedContactGram.ray, slideAt, stretchAt, dataAt, speedRate] <;> module

theorem covector_bound {speed width drift gradient radial angular stretch sine direction clock tangential : ℝ}
    (widthPos : 0 < width) (speedBound : √(1 + speed ^ 2) ≤ 1301 / 1000)
    (gradBound : |gradient| ≤ 2001 / 1000) (stretchBound : 1/2 ≤ stretch)
    (sineBound : |sine| ≤ 1) (signBound : |direction| = 1)
    (jet : √((radial - drift * angular) ^ 2 / (1 + speed ^ 2) + angular ^ 2 / width ^ 2) ≤ slopeGate)
    (angularEq : width * stretch * tangential = direction * angular)
    (timeEq : clock + (stretch * drift * width - sine * gradient) * tangential = direction * radial) :
    clock ^ 2 + tangential ^ 2 ≤ (1/16 : ℝ) ^ 2 := by
  let weight := 1 + speed ^ 2
  have weightPos : 0 < weight := by dsimp [weight]; positivity
  have weightLe : weight ≤ 4 := by
    have h := Real.sq_sqrt weightPos.le
    change √weight ≤ _ at speedBound
    nlinarith only [h, sq_le_sq₀ (Real.sqrt_nonneg weight) (by norm_num) |>.mpr speedBound]
  have total := (Real.sqrt_le_left (by norm_num [slopeGate] : 0 ≤ slopeGate)).mp jet
  change (radial - drift * angular) ^ 2 / weight + angular ^ 2 / width ^ 2 ≤ _ at total
  have nz := div_nonneg (sq_nonneg angular) (sq_nonneg width)
  have nt := div_nonneg (sq_nonneg (radial - drift * angular)) weightPos.le
  have hz : |angular| ≤ slopeGate * width := by
    apply abs_le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]; exact (div_le_iff₀ (sq_pos_of_pos widthPos)).mp (by linarith only [nt,total])
  have ht : |radial - drift * angular| ≤ 2 * slopeGate := by
    apply abs_le_of_sq_le_sq _ (by positivity)
    have bound := (div_le_iff₀ weightPos).mp (show (radial - drift * angular)^2 / weight ≤ slopeGate^2 by linarith only [nz,total])
    nlinarith only [bound,mul_le_mul_of_nonneg_left weightLe (sq_nonneg slopeGate)]
  have factorPos : 0 < stretch := by linarith only [stretchBound]
  have hzEq := congrArg abs angularEq
  simp only [abs_mul,abs_of_pos widthPos,abs_of_pos factorPos,signBound,one_mul] at hzEq
  have normalized : stretch * |tangential| ≤ slopeGate := by
    apply le_of_mul_le_mul_left (a := width) _ widthPos
    linarith only [hzEq,hz,show width * (stretch * |tangential|) = width * stretch * |tangential| by ring,
      mul_comm slopeGate width]
  have tanBound : |tangential| ≤ 2 * slopeGate := by nlinarith only [normalized,mul_le_mul_of_nonneg_right stretchBound (abs_nonneg tangential)]
  have clockEq : clock = direction * (radial - drift * angular) + (sine * gradient) * tangential := by
    linear_combination timeEq - drift * angularEq
  have gradSmall : |sine * gradient| ≤ 3 := by
    rw [abs_mul]
    exact (mul_le_mul sineBound gradBound (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have clockBound : |clock| ≤ 8 * slopeGate := by
    rw [clockEq]
    apply (abs_add_le ..).trans
    rw [abs_mul direction,signBound,one_mul,abs_mul (sine * gradient)]
    nlinarith only [ht,mul_le_mul gradSmall tanBound (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 3)]
  have ct := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr clockBound
  have tt := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr tanBound
  rw [sq_abs] at ct tt
  norm_num [slopeGate] at ct tt ⊢
  linarith

end Cartan.CoreSlabMeridianRates
