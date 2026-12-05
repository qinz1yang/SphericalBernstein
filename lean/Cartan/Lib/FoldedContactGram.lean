import Cartan.Lib.FoldedContactFiber

noncomputable section

open Filter Topology
open scoped InnerProductSpace

namespace Cartan.FoldedContactGram

open FoldedContactFiber

abbrev tangent (points : Field (Vec 3)) (time label : ℝ) := direction (derivAxis 1 points time label)

abbrev speedRate (points : Field (Vec 3)) (param time label : ℝ) :=
  deriv (fun angle => (measureSlice points param time angle).speed) label

abbrev ray (points : Field (Vec 3)) (time label angle : ℝ) :=
  (-Real.sin angle) • points time label + Real.cos angle • sliceNormal points time label

structure Frame (points : Field (Vec 3)) (param time label : ℝ) : Prop where
  pointUnit : ‖points time label‖ = 1
  normalUnit : ‖sliceNormal points time label‖ = 1
  tangentUnit : ‖tangent points time label‖ = 1
  pointNormal : ⟪points time label, sliceNormal points time label⟫_ℝ = 0
  pointTangent : ⟪points time label, tangent points time label⟫_ℝ = 0
  normalTangent : ⟪sliceNormal points time label, tangent points time label⟫_ℝ = 0
  positionDiff : DifferentiableAt ℝ (Function.uncurry points) (time, label)
  normalDiff : DifferentiableAt ℝ (Function.uncurry (sliceNormal points)) (time, label)
  positive : 0 < (measureSlice points param time label).length
  angularPoint : derivAxis 1 points time label =
    (measureSlice points param time label).length • tangent points time label
  angularNormal : let slice := measureSlice points param time label
    derivAxis 1 (sliceNormal points) time label = (-slice.curv 0 * slice.length) • tangent points time label
  timePoint : let slice := measureSlice points param time label
    timeRate param time • derivAxis 0 points time label = slice.speed • sliceNormal points time label +
      (slice.drift * slice.length) • tangent points time label
  timeNormal : let slice := measureSlice points param time label
    timeRate param time • derivAxis 0 (sliceNormal points) time label = (-slice.speed) • points time label +
      (-(speedRate points param time label / slice.length) - slice.curv 0 * slice.drift * slice.length) •
        tangent points time label

private theorem in_plane {along normal : Vec 3} (ha : ‖along‖ = 1) (hn : ‖normal‖ = 1)
    (orth : ⟪normal, along⟫_ℝ = 0) (an atn bn btn : ℝ) :
    ⟪an • normal + atn • along, bn • normal + btn • along⟫_ℝ = an * bn + atn * btn := by
  have rev : ⟪along, normal⟫_ℝ = 0 := (real_inner_comm ..).trans orth
  simp [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    ha, hn, orth, rev, mul_comm]

private theorem gram_plane {along normal : Vec 3} (ha : ‖along‖ = 1) (hn : ‖normal‖ = 1)
    (orth : ⟪normal, along⟫_ℝ = 0) (an atn bn btn : ℝ) :
    (1 + ‖an • normal + atn • along‖ ^ 2) * ‖bn • normal + btn • along‖ ^ 2 -
      ⟪an • normal + atn • along, bn • normal + btn • along⟫_ℝ ^ 2 =
      btn ^ 2 + bn ^ 2 + (an * btn - atn * bn) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [in_plane ha hn orth]
  ring

private theorem sqrt_factor (width slope area : ℝ) (positive : 0 < width) :
    Real.sqrt (width ^ 2 + slope ^ 2 + area ^ 2) =
      width * Real.sqrt (1 + (slope / width) ^ 2 + (area / width) ^ 2) := by
  have eqn : width ^ 2 + slope ^ 2 + area ^ 2 =
      width ^ 2 * (1 + (slope / width) ^ 2 + (area / width) ^ 2) := by
    field_simp [positive.ne']
  rw [eqn, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq positive.le]

theorem density_eq {points : Field (Vec 3)} {param time label angle : ℝ}
    (fr : Frame points param time label) (gapPos : ∀ index, sliceGap (points time label) index ≠ 0)
    (labelCos : Real.cos (3 * label) ≠ 0)
    (stretchPos : 0 < FoldedContactFiber.stretch ((measureSlice points param time label).curv 0) angle)
    (slopeX slopeZ : ℝ) :
    contactDensity points param time label angle slopeX slopeZ =
      (timeWeight param time / timeRate param time * Real.cos (3 * label)) *
        density (measureSlice points param time label) (speedRate points param time label) angle
          (timeRate param time * slopeX) slopeZ := by
  let sl := measureSlice points param time label
  let meridian := FoldedContactFiber.stretch (sl.curv 0) angle
  let rate := timeRate param time
  let speedZ := speedRate points param time label
  let along := tangent points time label
  let normal := ray points time label angle
  let surface := fun xx zz => parallelSlice points xx zz angle
  let timeVel := rate • (derivAxis 0 surface time label + slopeX • normal)
  let angleVel := derivAxis 1 surface time label + slopeZ • normal
  have normalDeriv : deriv (parallelSlice points time label) angle = normal :=
    (((Real.hasDerivAt_cos angle).smul_const (points time label)).add
      ((Real.hasDerivAt_sin angle).smul_const (sliceNormal points time label))).deriv
  have nUnit : ‖normal‖ = 1 := by
    have eq := in_plane fr.normalUnit fr.pointUnit fr.pointNormal (-Real.sin angle) (Real.cos angle)
      (-Real.sin angle) (Real.cos angle)
    change ⟪normal, normal⟫_ℝ = _ at eq
    rw [real_inner_self_eq_norm_sq] at eq
    nlinarith only [eq, norm_nonneg normal, Real.sin_sq_add_cos_sq angle]
  have ortho : ⟪normal, along⟫_ℝ = 0 := by
    simp [normal, ray, along, inner_add_left, real_inner_smul_left, fr.pointTangent, fr.normalTangent]
  have dx (field : Field (Vec 3)) (diff : DifferentiableAt ℝ (Function.uncurry field) (time,label)) :
      DifferentiableAt ℝ (fun arg => field arg label) time := by
    exact diff.comp (f := fun arg : ℝ => (arg,label)) time (by fun_prop)
  have dz (field : Field (Vec 3)) (diff : DifferentiableAt ℝ (Function.uncurry field) (time,label)) :
      DifferentiableAt ℝ (field time) label := by
    exact diff.comp (f := fun arg : ℝ => (time,arg)) label (by fun_prop)
  have hx : derivAxis 0 surface time label = Real.cos angle • derivAxis 0 points time label +
      Real.sin angle • derivAxis 0 (sliceNormal points) time label :=
    (((dx _ fr.positionDiff).hasDerivAt.const_smul (Real.cos angle)).add
      ((dx _ fr.normalDiff).hasDerivAt.const_smul (Real.sin angle))).deriv
  have hz : derivAxis 1 surface time label = Real.cos angle • derivAxis 1 points time label +
      Real.sin angle • derivAxis 1 (sliceNormal points) time label :=
    (((dz _ fr.positionDiff).hasDerivAt.const_smul (Real.cos angle)).add
      ((dz _ fr.normalDiff).hasDerivAt.const_smul (Real.sin angle))).deriv
  have timeEq : timeVel = (sl.speed + rate * slopeX) • normal +
      (meridian * sl.drift * sl.length - Real.sin angle * speedZ / sl.length) • along := by
    dsimp only [timeVel]; rw [hx, smul_add, smul_add, smul_comm rate, smul_comm rate (Real.sin angle)]
    rw [show rate • derivAxis 0 points time label = _ from fr.timePoint,
      show rate • derivAxis 0 (sliceNormal points) time label = _ from fr.timeNormal]
    ext index
    simp [normal, ray, along, meridian, FoldedContactFiber.stretch, sl, rate, speedZ, PiLp.add_apply, PiLp.smul_apply]
    ring
  have angleEq : angleVel = slopeZ • normal + (sl.length * meridian) • along := by
    dsimp only [angleVel]; rw [hz, fr.angularNormal, fr.angularPoint]
    ext index
    simp [along, sl, meridian, FoldedContactFiber.stretch, PiLp.add_apply, PiLp.smul_apply]
    ring
  have merPos : 0 < sl.length * meridian := mul_pos fr.positive stretchPos
  have cancel : ((sl.speed + rate * slopeX) * (sl.length * meridian) -
      (meridian * sl.drift * sl.length - Real.sin angle * speedZ / sl.length) * slopeZ) /
        (sl.length * meridian) = sl.speed + (rate * slopeX - sl.drift * slopeZ) +
        Real.sin angle * (speedZ * slopeZ / (sl.length ^ 2 * meridian)) := by
    field_simp [show sl.length ≠ 0 from fr.positive.ne', show meridian ≠ 0 from stretchPos.ne']
    ring
  let area := (1 + ‖timeVel‖ ^ 2) * ‖angleVel‖ ^ 2 - ⟪timeVel, angleVel⟫_ℝ ^ 2
  have gram : Real.sqrt area = sl.length * meridian * Real.sqrt
      (1 + (slopeZ / (sl.length * meridian)) ^ 2 + (sl.speed + (rate * slopeX - sl.drift * slopeZ) +
        Real.sin angle * (speedZ * slopeZ / (sl.length ^ 2 * meridian))) ^ 2) := by
    rw [← cancel]
    dsimp only [area]
    rw [timeEq, angleEq, gram_plane fr.tangentUnit nUnit ortho]
    exact sqrt_factor _ _ _ merPos
  unfold contactDensity
  dsimp only
  rw [normalDeriv]
  change timeWeight param time / rate * Real.sqrt area * _ = _
  rw [gram, parallel_gap_product (param := param) gapPos]
  have jac : sl.jac * Real.cos (3 * label) = sl.length * ∏ index : Fin 3, sliceGap (points time label) index :=
    div_mul_cancel₀ _ labelCos
  unfold density jacobian
  rw [Fin.prod_univ_succ (fun index : Fin 4 => FoldedContactFiber.stretch (sl.curv index) angle)]
  change _ = (timeWeight param time / rate * Real.cos (3 * label)) * (sl.jac * (meridian * _) * _)
  linear_combination -(timeWeight param time / rate * meridian *
    (∏ index : Fin 3, FoldedContactFiber.stretch (sl.curv index.succ) angle) * Real.sqrt
      (1 + (slopeZ / (sl.length * meridian)) ^ 2 + (sl.speed + (rate * slopeX - sl.drift * slopeZ) +
        Real.sin angle * (speedZ * slopeZ / (sl.length ^ 2 * meridian))) ^ 2)) * jac

end Cartan.FoldedContactGram
