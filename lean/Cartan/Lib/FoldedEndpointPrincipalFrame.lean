import Cartan.Lib.FoldedEndpointOrbitTangents
import Cartan.Lib.FoldedEndpointMeridianTrace

noncomputable section

open Set Function Matrix
open scoped InnerProductSpace Matrix.Norms.Frobenius

namespace Cartan.FoldedEndpointPrincipalFrame

open Folded Round FoldedBindingAmbient FoldedEndpointOrbitTangents

theorem sum_orthonormal {left right : Type*} {size : ℕ} {first : left → Vec size} {second : right → Vec size}
    (hl : Orthonormal ℝ first) (hr : Orthonormal ℝ second) (mixed : ∀ idx other, ⟪first idx,second other⟫_ℝ = 0) :
    Orthonormal ℝ (Sum.elim first second) := by
  classical
  apply orthonormal_iff_ite.mpr
  rintro (idx | idx) (other | other)
  · simpa using orthonormal_iff_ite.mp hl idx other
  · simp [mixed]
  · simp; exact (real_inner_comm (first other) (second idx)).trans (mixed other idx)
  · simpa using orthonormal_iff_ite.mp hr idx other

private theorem axis_inner {size : ℕ} (idx other : Fin size) : ⟪axis idx,axis other⟫_ℝ = if idx = other then 1 else 0 := by
  simpa only [EuclideanSpace.basisFun_apply,axis] using (EuclideanSpace.basisFun (Fin size) ℝ).inner_eq_ite idx other

theorem rotated_orthonormal (dim : ℕ) : Orthonormal ℝ (rotationTangent dim) := by
  apply orthonormal_iff_ite.mpr
  intro idx other
  simp only [rotationTangent,pack_inner,inner_zero_left,zero_mul,add_zero,zero_add,axis_inner,offSlot]
  fin_cases idx <;> fin_cases other <;> rfl

theorem axial_orthonormal (size : ℕ) : Orthonormal ℝ (fun index : Fin size => axialVector (axis index.succ)) := by
  apply orthonormal_iff_ite.mpr
  intro idx other
  simp only [axialVector,pack_inner,inner_zero_left,zero_mul,add_zero,axis_inner,Fin.succ_inj]

theorem rotation_axial {dim : ℕ} (index : Fin 3) (velocity : Vec dim) : ⟪rotationTangent dim index,axialVector velocity⟫_ℝ = 0 := by
  simp [rotationTangent,axialVector,pack_inner]

theorem rotation_meridian {dim : ℕ} (vector : Vec dim) (index : Fin 3) (sample : Vec 4) :
    ⟪rotationTangent dim index,meridianPoint vector sample⟫_ℝ = 0 := by
  rw [(targetCoords dim).eq_symm_apply.mpr (meridian_blocks vector sample),rotationTangent,pack_inner]
  simp only [inner_zero_left,zero_mul,add_zero,zero_add]
  rw [real_inner_comm,PhysicalFoldedBlockTests.diagonal_inner]
  fin_cases index <;> norm_num [axis,offSlot,PiLp.single_apply]

theorem axial_meridian {dim : ℕ} (vector velocity : Vec dim) (orth : ⟪velocity,vector⟫_ℝ = 0) (sample : Vec 4) :
    ⟪axialVector velocity,meridianPoint vector sample⟫_ℝ = 0 := by
  rw [(targetCoords dim).eq_symm_apply.mpr (meridian_blocks vector sample),axialVector,pack_inner]
  simp [real_inner_smul_right,orth]

theorem successor_orthogonal {size : ℕ} (idx : Fin size) : ⟪axis idx.succ,axis (0 : Fin (size+1))⟫_ℝ = 0 := by
  simp [axis_inner]

theorem placed_orthonormal {size : ℕ} {vel : Fin 2 → Vec 4} (hv : Orthonormal ℝ vel) :
    let vector := axis (0 : Fin (size+1))
    Orthonormal ℝ (Sum.elim (fun idx => meridianPoint vector (vel idx))
      (Sum.elim (rotationTangent (size+1)) (fun idx : Fin size => axialVector (axis idx.succ)))) := by
  let vector := axis (0 : Fin (size+1))
  have unit : ‖vector‖ = 1 := by simp [vector,axis]
  refine sum_orthonormal ?_ (sum_orthonormal (rotated_orthonormal _) (axial_orthonormal _) (fun idx other => rotation_axial idx _)) ?_
  · apply orthonormal_iff_ite.mpr
    intro idx other
    change ⟪PhysicalGraphPlacement.meridian vector unit (vel idx),PhysicalGraphPlacement.meridian vector unit (vel other)⟫_ℝ = _
    rw [LinearIsometry.inner_map_map]; exact orthonormal_iff_ite.mp hv idx other
  · rintro idx (other | other)
    · exact (real_inner_comm ..).trans (rotation_meridian _ other _)
    · exact (real_inner_comm ..).trans (axial_meridian _ _ (successor_orthogonal other) _)

end Cartan.FoldedEndpointPrincipalFrame
