import Cartan.Lib.AxialReflectionSecants
import Cartan.Lib.RoundFrameTangentProjection

noncomputable section

open Set
open scoped InnerProductSpace

namespace Cartan.AxialBudgetNormalFactor

open Round Axial FrameTangentProjection

theorem radicand_pos {surface : Set (Sphere 6)} {normal : Space 7 → Space 7}
    (reflected : Reflected surface normal) {point : Space 7} (member : point ∈ inSpace surface)
    {scale : ℝ} (scaleNonneg : 0 ≤ scale) : 0 < 1 - (1 - scale) * axial (normal point) ^ 2 := by
  by_cases face : axial point = 0
  · simp [AxialReflectionSecants.normal_axial_zero reflected member face]
  obtain ⟨patch, valid⟩ := reflected.1 point member
  obtain ⟨unitNormal, perp, _⟩ := reflected.2.1.2 point patch valid
  rw [valid.1] at perp
  have unitPoint : ‖point‖ = 1 := by
    obtain ⟨pos, _, rfl⟩ := member
    exact mem_sphere_zero_iff_norm.mp pos.property
  let pole : Space 7 := axis (Fin.last 6)
  have coord (pos : Space 7) : ⟪pole, pos⟫_ℝ = axial pos := by
    simp [pole, axis, axial, EuclideanSpace.inner_single_left]
  have sqbound := real_inner_self_nonneg (x := project point (normal point) pole)
  rw [project_pair, project_twice point (normal point) pole (by simp [unitPoint])
    (by simp [unitNormal]) perp] at sqbound
  simp only [project, coord] at sqbound
  change 0 ≤ axial pole - axial point * axial point - axial (normal point) * axial (normal point) at sqbound
  have poleHeight : axial pole = 1 := by simp [axial, pole, axis]
  rw [poleHeight] at sqbound
  nlinarith [sq_pos_of_ne_zero face, mul_nonneg scaleNonneg (sq_nonneg (axial (normal point)))]

end Cartan.AxialBudgetNormalFactor
