import Cartan.Lib.FoldedLogMeridianModel
import Cartan.Lib.CoreSlabOrbitCoordinates
import Cartan.Lib.CylinderDriftScalingLimits
import Cartan.Lib.CylinderLiftCoordinates
import Cartan.Lib.PhysicalFoldedBlockTests

noncomputable section

open Set Filter Topology Function
open scoped ContDiff InnerProductSpace Matrix.Norms.Frobenius

namespace Cartan.FoldedSlabCenterLocation

open Folded FoldedCoreSlab AngularCylinder Round Cylinder

theorem weights {param : ℝ} (positive : 0 < param) (logq : ℝ) :
    let clock := timeAt param logq
    0 < clock ∧ Real.tanh clock = FoldedLogMeridianWeights.axis param logq ∧
      warp clock = FoldedLogMeridianWeights.radius param logq := by
  intro clock
  let axial := FoldedLogMeridianWeights.axis param logq
  let factor := √param / Real.exp logq
  have root := Real.sqrt_pos.mpr positive
  have expPos := Real.exp_pos logq
  have clockEq : clock = Real.arsinh (Real.exp logq / √param) := by simp [clock,timeAt,stripTime,positive.ne']
  have clockPos : 0 < clock := by rw [clockEq,Real.arsinh_pos_iff]; exact div_pos expPos root
  have sinhEq : Real.sinh clock = Real.exp logq / √param := by rw [clockEq,Real.sinh_arsinh]
  have warpEq : warp clock = factor * Real.tanh clock := by
    rw [Real.tanh_eq_sinh_div_cosh,sinhEq]; dsimp [factor,warp]; field_simp
  have radEq : FoldedLogMeridianWeights.radius param logq = factor * axial := by
    simp [FoldedLogMeridianWeights.radius,Real.exp_neg,factor,axial,div_eq_mul_inv]
  have first := warp_sq_add_tanh_sq clock
  have second := FoldedLogMeridianWeights.unit_weights positive logq
  rw [warpEq,mul_pow] at first
  rw [radEq,mul_pow] at second
  change factor ^ 2 * axial ^ 2 + axial ^ 2 = 1 at second
  have square : Real.tanh clock ^ 2 = axial ^ 2 := by
    apply mul_left_cancel₀ (show (1 + factor ^ 2) ≠ 0 by positivity)
    linarith only [first,second]
  have axisEq := (sq_eq_sq₀ (tanh_pos_of_time clockPos).le (FoldedLogMeridianWeights.axis_pos positive logq).le).mp square
  exact ⟨clockPos,axisEq,by rwa [warpEq,axisEq,← radEq]⟩

theorem drift_eq (dim : ℕ) (hd : 2 ≤ dim) {clock : ℝ} (positive : 0 < clock) :
    radialDrift (SharpContinuation.parameter dim) clock = drift dim clock := by
  have denom : (0 : ℝ) < (dim : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < dim by omega))
  have hp : 0 < SharpContinuation.parameter dim := div_pos (by norm_num) denom
  have law := ((scalingLaws_of_two_le dim hd).2 clock positive).2.2.2.1
  change scaledDrift (SharpContinuation.parameter dim) (√(SharpContinuation.parameter dim) * Real.sinh clock) = _ at law
  simpa only [radialDrift,radialVariable,ite_eq_right_iff.mpr (fun zero => (hp.ne' zero).elim),scaledDrift,
    add_comm (SharpContinuation.parameter dim)] using law

theorem join_blocks {dim : ℕ} (front : Vec dim) (matrix : Vec 5) (last : ℝ) :
    FoldedBindingAmbient.targetCoords dim (join front (appendReal matrix last)) = (front,matrix,last) := by
  let whole := join front (appendReal matrix last)
  change (((split dim 6) whole).fst,frame.symm (frame (((split 5 1) (((split dim 6) whole).snd)).fst)),
    lastCoord (((split 5 1) (((split dim 6) whole).snd)).snd)) = _
  rw [show (split dim 6) whole = _ from Polar.split_join_blocks front (appendReal matrix last),frame.symm_apply_apply]
  congr 1
  exact Prod.ext (by ext idx; fin_cases idx <;> rfl) (by rfl)

theorem placed_insert {dim : ℕ} (dir : Vec dim) (rotation : FoldedBindingDisk.Rotation)
    (vec : Vec 3) (axial : ℝ) :
    act rotation 1 (meridianPoint dir (FoldedLogMeridianModel.insert (vec,axial))) =
      join (axial • dir) (CoreSlabOrbitCoordinates.lift rotation false vec) := by
  apply (FoldedBindingAmbient.targetCoords dim).injective
  change FoldedBindingAmbient.targetCoords dim (PhysicalFoldedBlockTests.placed rotation dir _) =
    FoldedBindingAmbient.targetCoords dim (join (axial • dir) (appendReal (FoldedBindingDisk.rotatedMatrix rotation (vec 0) (vec 1)) (vec 2)))
  rw [PhysicalFoldedBlockTests.placed_blocks,join_blocks]; rfl

theorem model_location {dim : ℕ} {param : ℝ} (hp : 0 < param) (sectionMap : Field (Vec 4))
    (logq label : ℝ) (rotation : FoldedBindingDisk.Rotation) (dir : Vec dim) :
    let pos := ray param sectionMap logq label 0 rotation
    act rotation 1 (meridianPoint dir (FoldedLogMeridianModel.model param sectionMap 0 logq label)) =
      location pos.1 pos.2 dir := by
  let angular := parallelSlice (sectionSlice sectionMap) logq label 0
  change act rotation 1 (meridianPoint dir (FoldedLogMeridianModel.insert
    (FoldedLogMeridianWeights.radius param logq • angular,FoldedLogMeridianWeights.axis param logq))) =
    join (Real.tanh (timeAt param logq) • dir) (warp (timeAt param logq) • CoreSlabOrbitCoordinates.lift rotation false angular)
  rw [placed_insert,map_smul,(weights hp logq).2.1,(weights hp logq).2.2]

theorem model_radius {param : ℝ} (hp : 0 < param) (sectionMap : Field (Vec 4)) (logq label : ℝ) :
    warp (timeAt param logq) = √(1 - (FoldedLogMeridianModel.model param sectionMap 0 logq label 2) ^ 2) := by
  change warp (timeAt param logq) = √(1 - (FoldedLogMeridianWeights.axis param logq) ^ 2)
  rw [(weights hp logq).2.2,← Real.sqrt_sq (FoldedLogMeridianWeights.radius_pos hp logq).le]
  congr 1; linarith only [FoldedLogMeridianWeights.unit_weights hp logq]

end Cartan.FoldedSlabCenterLocation
