import Cartan.Defs
import Cartan.Lib.AngularFrameArea

noncomputable section

open Matrix
open scoped InnerProductSpace Matrix

namespace Cartan.RaySlopeGramCoordinates

theorem area_coordinates {dim amb : ℕ} (horizontal : Vec dim →L[ℝ] Vec amb)
    (velocity : Vec amb) (rank : Function.Injective fun pair : Vec dim × ℝ =>
      horizontal pair.1 + pair.2 • velocity) :
    ∃ (weight speed : ℝ) (offset : Vec dim) (metric : SqMat dim),
      0 < weight ∧ 0 < speed ∧ metric.PosDef ∧ ∀ slope : Vec dim,
      Real.sqrt (gram ℝ (fun index => horizontal (EuclideanSpace.single index 1) +
        slope index • velocity)).det = weight * Real.sqrt (1 +
          ⟪offset + speed • slope, Matrix.toEuclideanCLM (𝕜 := ℝ) metric
            (offset + speed • slope)⟫_ℝ) := by
  classical
  have velocity_ne : velocity ≠ 0 := by
    intro zeroVelocity
    have same : ((0 : Vec dim), (0 : ℝ)) = (0, 1) := rank (by simp [zeroVelocity])
    exact zero_ne_one (congrArg Prod.snd same)
  have speed_pos := norm_pos_iff.mpr velocity_ne
  let component : Vec dim →L[ℝ] ℝ := (‖velocity‖ ^ 2)⁻¹ • (innerSL ℝ velocity).comp horizontal
  let transverse := horizontal - component.smulRight velocity
  have injective : Function.Injective transverse := by
    intro left right equal
    have pairs : (left, -component left) = (right, -component right) := by
      apply rank
      change horizontal left - component left • velocity = horizontal right - component right • velocity at equal
      simpa only [neg_smul, sub_eq_add_neg] using equal
    exact congrArg Prod.fst pairs
  let basis := EuclideanSpace.basisFun (Fin dim) ℝ
  let frame := fun index => transverse (basis index)
  have independent : LinearIndependent ℝ frame :=
    basis.toBasis.linearIndependent.map' transverse.toLinearMap (LinearMap.ker_eq_bot.mpr injective)
  have gram_pos := Matrix.posDef_gram_of_linearIndependent independent
  have perp (index : Fin dim) : ⟪frame index, velocity⟫_ℝ = 0 := by
    change ⟪horizontal (basis index) - component (basis index) • velocity, velocity⟫_ℝ = 0
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    simp only [component, _root_.smul_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, smul_eq_mul, real_inner_comm velocity (horizontal (basis index))]
    field_simp [speed_pos.ne'] <;> ring
  have perp' (index : Fin dim) : ⟪velocity, frame index⟫_ℝ = 0 :=
    (real_inner_comm ..).trans (perp index)
  let offset : Vec dim := WithLp.toLp 2 (fun index => ‖velocity‖ * component (basis index))
  refine ⟨Real.sqrt (gram ℝ frame).det, ‖velocity‖, offset, (gram ℝ frame)⁻¹,
    Real.sqrt_pos.mpr gram_pos.det_pos, speed_pos, gram_pos.inv, ?_⟩
  intro slope
  let raised := offset + ‖velocity‖ • slope
  have tangents : (fun index => horizontal (EuclideanSpace.single index 1) + slope index • velocity) =
      fun index => frame index + (component (basis index) + slope index) • velocity := by
    funext index
    change horizontal (EuclideanSpace.single index 1) + slope index • velocity =
      (horizontal (basis index) - component (basis index) • velocity) + _
    rw [add_smul, show basis index = EuclideanSpace.single index 1 from
      EuclideanSpace.basisFun_apply (Fin dim) ℝ index]
    abel
  have update : gram ℝ (fun index => frame index + (component (basis index) + slope index) • velocity) =
      gram ℝ frame + vecMulVec (fun index => raised index) (fun index => raised index) := by
    ext row col
    simp only [gram_apply, Matrix.add_apply, vecMulVec_apply, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, perp, perp', real_inner_self_eq_norm_sq]
    change _ = _ + (‖velocity‖ * component (basis row) + ‖velocity‖ * slope row) *
      (‖velocity‖ * component (basis col) + ‖velocity‖ * slope col)
    ring
  rw [tangents, update, Angular.det_add_vecMulVec (isUnit_iff_ne_zero.mpr gram_pos.det_pos.ne'),
    Real.sqrt_mul gram_pos.det_pos.le, Matrix.inner_toEuclideanCLM]

end Cartan.RaySlopeGramCoordinates
