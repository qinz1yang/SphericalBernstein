import Cartan.Lib.LevelCylinderGeometry
import Cartan.Lib.PolarSectionBlocks

noncomputable section

open scoped InnerProductSpace

namespace Cartan.Cylinder

open Cartan.Round

def horizontalCLM : Space 7 →L[ℝ] Space 6 :=
  LinearMap.toContinuousLinearMap { toFun := horizontal, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

def axialCLM : Space 7 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap { toFun := axial, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

theorem inner_horizontal_axial (left right : Space 7) :
    ⟪left, right⟫_ℝ = ⟪horizontal left, horizontal right⟫_ℝ + axial left * axial right := by
  simp only [PiLp.inner_apply, Real.inner_apply]
  rw [Fin.sum_univ_castSucc]
  simp [horizontal, axial, mul_comm]

theorem horizontal_appendReal (vec : Space 6) (value : ℝ) : horizontal (appendReal vec value) = vec := by
  ext index
  simp [horizontal, appendReal]

theorem axial_appendReal (vec : Space 6) (value : ℝ) : axial (appendReal vec value) = value := by
  exact Fin.snoc_last (α := fun _ : Fin 7 => ℝ) value (fun index : Fin 6 => vec index)

theorem join_inner {front back : ℕ} (left left' : Space front) (right right' : Space back) :
    ⟪join left right, join left' right'⟫_ℝ = ⟪left, left'⟫_ℝ + ⟪right, right'⟫_ℝ := by
  rw [← (Cartan.split front back).inner_map_map, Cartan.Polar.split_join_blocks, Cartan.Polar.split_join_blocks]
  rfl

def joinCLM (front back : ℕ) : (Space front × Space back) →L[ℝ] Space (front + back) :=
  (Cartan.split front back).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (Space front) (Space back)).symm.toContinuousLinearMap

theorem joinCLM_apply {front back : ℕ} (left : Space front) (right : Space back) :
    joinCLM front back (left, right) = join left right := by
  apply (Cartan.split front back).injective
  rw [Cartan.Polar.split_join_blocks]
  exact (Cartan.split front back).apply_symm_apply _

abbrev warp (time : ℝ) := (Real.cosh time)⁻¹

theorem warp_sq_add_tanh_sq (time : ℝ) : warp time ^ 2 + Real.tanh time ^ 2 = 1 := by
  rw [Real.tanh_eq_sinh_div_cosh]
  unfold warp
  field_simp [(Real.cosh_pos time).ne']
  linarith [Real.cosh_sq_sub_sinh_sq time]

theorem warp_pos (time : ℝ) : 0 < warp time := inv_pos.mpr (Real.cosh_pos time)

theorem tanh_pos_of_time {time : ℝ} (ht : 0 < time) : 0 < Real.tanh time := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr ht) (Real.cosh_pos _)

theorem hasDerivAt_warp (time : ℝ) : HasDerivAt warp (-(warp time * Real.tanh time)) time := by
  convert ((Real.hasDerivAt_cosh time).inv (Real.cosh_pos time).ne') using 1
  rw [Real.tanh_eq_sinh_div_cosh]
  unfold warp
  ring

theorem hasDerivAt_tanh_warp (time : ℝ) : HasDerivAt Real.tanh (warp time ^ 2) time := by
  rw [show Real.tanh = fun val => Real.sinh val / Real.cosh val from funext Real.tanh_eq_sinh_div_cosh]
  convert (Real.hasDerivAt_sinh time).div (Real.hasDerivAt_cosh time) (Real.cosh_pos time).ne' using 1
  unfold warp
  rw [← pow_two, ← pow_two, Real.cosh_sq_sub_sinh_sq]
  ring

end Cartan.Cylinder
