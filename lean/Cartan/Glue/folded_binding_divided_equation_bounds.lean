import Cartan.Spec.folded_binding_divided_equation_bounds
import Cartan.Spec.binding_disk_flat_first_jet_bounds
import Cartan.Spec.binding_divided_closed_site_smooth
import Cartan.Spec.binding_divided_signed_ray_law
import Cartan.Spec.binding_divided_height_window_estimates
import Cartan.Spec.binding_polar_center_slope_comparison
import Cartan.Spec.binding_divided_spatial_partials_small

namespace Cartan.Glue

open BindingDiskAngularInversion SharpContinuation

theorem folded_binding_divided_equation_bounds :
    Cartan.Spec.binding_disk_flat_first_jet_bounds →
    Cartan.Spec.binding_divided_closed_site_smooth →
    Cartan.Spec.binding_divided_signed_ray_law →
    Cartan.Spec.binding_divided_height_window_estimates →
    Cartan.Spec.binding_polar_center_slope_comparison →
    Cartan.Spec.binding_divided_spatial_partials_small →
    Cartan.Spec.folded_binding_divided_equation_bounds := by
  intro jets regular signed vertical metric spatial moving param paramPos tube rows rowsSmooth
    sectionMap buffer polar diskWidth diskPos bound boundPos limit limitPos
  obtain ⟨heightWidth, heightPos, heightBounds⟩ :=
    vertical moving param paramPos tube rows rowsSmooth buffer polar diskWidth diskPos bound boundPos
  obtain ⟨metricWidth, metricPos, compareSlope⟩ := metric param paramPos sectionMap polar
  obtain ⟨spatialWidth, spatialPos, smallPartials⟩ := spatial param paramPos sectionMap polar
    diskWidth diskPos bound boundPos (1 / 720000) (by norm_num)
  let width := min (min limit diskWidth) (min heightWidth (min metricWidth spatialWidth))
  have leftLe : width ≤ min limit diskWidth := min_le_left ..
  have rightLe : width ≤ min heightWidth (min metricWidth spatialWidth) := min_le_right ..
  have diskLe := leftLe.trans (min_le_right ..)
  have heightLe := rightLe.trans (min_le_left ..)
  have pairLe := rightLe.trans (min_le_right ..)
  have shrink {angles : Set ℝ} {outer : ℝ} {site : ℝ × ℝ} (leWidth : width ≤ outer)
      (inside : site ∈ sites param width angles) : site ∈ sites param outer angles :=
    ⟨lt_of_lt_of_le inside.1 leWidth, inside.2⟩
  have positiveLabels : Set.Ioo (0 : ℝ) (Real.pi / 6) ⊆ labels := by
    intro label inside
    exact ⟨(by linarith [Real.pi_pos] : -(Real.pi / 6) ≤ 0).trans inside.1.le, inside.2.le⟩
  refine ⟨width, lt_min (lt_min limitPos diskPos) (lt_min heightPos (lt_min metricPos spatialPos)),
    leftLe.trans (min_le_left ..), ?_⟩
  intro scalar disk
  have firstJet := jets diskWidth diskPos bound boundPos scalar disk
  have smoothAt := regular moving param paramPos tube rows rowsSmooth buffer diskWidth diskPos scalar disk.smooth
  have reflectAt := signed moving param paramPos tube rows rowsSmooth buffer diskWidth diskPos scalar disk.rotated disk.odd
  have heights := heightBounds scalar firstJet
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨site, amp⟩ inside
    exact (smoothAt site (shrink diskLe inside.1) amp).continuousAt.continuousWithinAt
  · intro site inside amp _
    exact smoothAt site ⟨lt_of_lt_of_le inside.1 diskLe, positiveLabels inside.2⟩ amp
  · intro site inside
    exact (heights site (shrink heightLe inside)).1
  · intro site inside amp ampIn
    exact (heights site (shrink heightLe inside)).2 amp ampIn
  · intro site inside amp _
    exact reflectAt site (shrink diskLe inside) amp
  · intro site inside amp ampIn
    let field := fun logq label => dividedEquation param sectionMap scalar ((logq, label), amp)
    have compare := compareSlope site (shrink (pairLe.trans (min_le_left ..)) inside) field
    have small := smallPartials scalar firstJet site (shrink (pairLe.trans (min_le_right ..)) inside) amp ampIn
    exact compare.trans ((mul_le_mul_of_nonneg_left small (by norm_num : (0 : ℝ) ≤ 3)).trans
      (by norm_num : 3 * (1 / 720000 : ℝ) ≤ 1 / 240000))

end Cartan.Glue
