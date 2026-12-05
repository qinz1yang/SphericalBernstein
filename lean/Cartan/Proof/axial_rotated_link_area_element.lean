import Cartan.Spec.axial_rotated_link_area_element
import Cartan.Lib.AxialHorizontalArea
import Cartan.Lib.RoundNormalPatchShell

noncomputable section

open Set Metric Filter
open scoped InnerProductSpace Topology ContDiff

namespace Cartan.Proof

open Cartan.Round Cartan.Axial Cartan.AxialLinkJacobian

theorem axial_rotated_link_area_element : Cartan.Spec.axial_rotated_link_area_element := by
  intro dim dim_ge surface point height_pos patch patch_at normal normal_at direction unit
  obtain ⟨rfl, domain, mem, opened, smooth, injective, _, neighborhood, _, image_eq⟩ := patch_at
  have unit_chart (coord) (coord_mem : coord ∈ domain) : ‖patch.chart coord‖ = 1 := by
    have image_mem : patch.chart coord ∈ patch.chart '' domain := ⟨coord, coord_mem, rfl⟩
    rw [image_eq] at image_mem
    obtain ⟨sphere_point, _, eqn⟩ := image_mem.1
    rw [← eqn]
    exact mem_sphere_zero_iff_norm.mp sphere_point.property
  have diff := (smooth.contDiffAt (opened.mem_nhds mem)).differentiableAt (by simp)
  have indep : LinearIndependent ℝ (first patch.chart patch.base) := by
    let deriv := (fderiv ℝ patch.chart patch.base).toLinearMap
    have ker_eq : LinearMap.ker deriv = ⊥ := LinearMap.ker_eq_bot.mpr (injective _ mem)
    change LinearIndependent ℝ (fun idx => deriv (axis idx))
    simpa only [Function.comp_def, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, axis] using
      (EuclideanSpace.basisFun (Fin 5) ℝ).toBasis.linearIndependent.map' deriv ker_eq
  have radial := tangent_orthogonal_to_radius diff (Filter.mem_of_superset (opened.mem_nhds mem) unit_chart)
  have pp : ⟪patch.chart patch.base, patch.chart patch.base⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, unit_chart _ mem, one_pow]
  have nn : ⟪normal, normal⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, normal_at.1, one_pow]
  obtain ⟨pos, small⟩ := physical_scale_bounds dim_ge
  have area_eq := horizontal_area_of_frame diff indep normal pp nn normal_at.2.1
    (fun idx => radial (axis idx)) normal_at.2.2 pos small direction unit
  dsimp only
  rw [area_eq, ← mul_assoc, weight_from_fiber_power dim_ge height_pos]

end Cartan.Proof
