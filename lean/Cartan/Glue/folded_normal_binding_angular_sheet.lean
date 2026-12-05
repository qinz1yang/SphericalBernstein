import Cartan.Spec.folded_normal_binding_angular_sheet
import Cartan.Spec.folded_binding_base_scalar_chart
import Cartan.Spec.folded_binding_perturbed_scalar_charts
import Cartan.Spec.folded_binding_divided_equation_bounds
import Cartan.Spec.binding_monotone_collar_roots
import Cartan.Spec.folded_binding_punctured_disk_samples
import Cartan.Spec.binding_disk_closure_through_axis
import Cartan.Lib.FoldedEndpointBindingLimit
import Cartan.Proof.cartan_folded_binding_polar_meridian

namespace Cartan.Glue

open BindingDiskAngularInversion Folded FoldedBindingCollar SharpContinuation

theorem folded_normal_binding_angular_sheet :
    Cartan.Spec.folded_binding_base_scalar_chart →
    Cartan.Spec.folded_binding_perturbed_scalar_charts →
    Cartan.Spec.folded_binding_divided_equation_bounds →
    Cartan.Spec.binding_monotone_collar_roots →
    Cartan.Spec.folded_binding_punctured_disk_samples →
    Cartan.Spec.binding_disk_closure_through_axis →
    Cartan.Spec.folded_normal_binding_angular_sheet := by
  intro baseChart perturb estimates roots coverage closeDisk moving dim large param tube rows cap
    sectionMap buffer base height normal presentation _ signed
  have dimReal : (8 : ℝ) ≤ dim := by exact_mod_cast large
  have paramPos : 0 < param := div_pos (by norm_num) (by linarith : 0 < (dim : ℝ) - 1)
  have regular := fun band => (cap band).1
  obtain ⟨polar⟩ := Cartan.Proof.cartan_folded_binding_polar_meridian moving param paramPos tube rows cap buffer
  have poles (point : Sphere (dim + 5)) (fixed : sigma point = point) : point ∈ base := by
    rw [← presentation.image]
    exact FoldedEndpointBindingLimit.fixed_in_graph moving rows paramPos presentation.odd point fixed
  obtain ⟨initial, initialPos, scalar, origin, smooth, chart⟩ := baseChart dim large base normal signed poles
  obtain ⟨diskWidth, diskPos, bound, boundPos, radius, radiusPos, disks⟩ :=
    perturb dim large base normal signed initial initialPos scalar origin smooth chart
  obtain ⟨limit, limitPos, limitDisk, samples⟩ :=
    coverage moving dim large tube rows regular buffer polar diskWidth diskPos bound boundPos
  obtain ⟨width, widthPos, widthLimit, equations⟩ :=
    estimates moving param paramPos tube rows regular buffer polar diskWidth diskPos bound boundPos limit limitPos
  refine ⟨width / 2, half_pos widthPos, radius, radiusPos, ?_⟩
  intro offset offsetSmooth small physicalImage symmetric
  obtain ⟨field, bounded, image⟩ := disks offset offsetSmooth small symmetric
  obtain ⟨angle, root⟩ := roots param sectionMap width (dividedEquation param sectionMap field)
    paramPos widthPos (equations field bounded)
  have punctured := samples width widthPos widthLimit field angle bounded root
  have within := widthLimit.trans limitDisk
  have closed := closeDisk dim _ field diskWidth width widthPos within bounded.origin bounded.smooth.continuousOn punctured
  rw [show 2 * (width / 2) = width by ring]
  refine ⟨angle, ⟨?_, root.continuousHeight, root.smoothHeight, root.odd, root.size, root.slope⟩⟩
  intro point member
  exact (closed point member).trans (image point (lt_of_lt_of_le member within)).symm

end Cartan.Glue
