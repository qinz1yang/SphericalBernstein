import Cartan.Spec.folded_core_slab_level_presentation
import Cartan.Spec.folded_slab_smooth_ray_map
import Cartan.Spec.folded_slab_ray_inverse
import Cartan.Spec.folded_slab_angular_distance_unit
import Cartan.Spec.folded_slab_invariant_height_lift
import Cartan.Spec.folded_slab_chart_carrier
import Cartan.Proof.cartan_folded_smoothed_slice_buffer

namespace Cartan.Glue

theorem folded_core_slab_level_presentation :
    Cartan.Spec.folded_slab_smooth_ray_map →
    Cartan.Spec.folded_slab_ray_inverse →
    Cartan.Spec.folded_slab_angular_distance_unit →
    Cartan.Spec.folded_slab_invariant_height_lift →
    Cartan.Spec.folded_slab_chart_carrier →
    Cartan.Spec.folded_core_slab_level_presentation := by
  intro rayMap inverse unit lift carrier moving dim lower param tube cylinder
  have paramPos : 0 < param := by
    change 0 < 3 / ((dim : ℝ) - 1)
    have dimBound : (8 : ℝ) ≤ dim := by exact_mod_cast lower
    exact div_pos (by norm_num) (by linarith)
  obtain ⟨cutoff, positive, bufferAt⟩ := Proof.cartan_folded_smoothed_slice_buffer moving dim lower tube
  refine ⟨cutoff, positive, ?_⟩
  intro rows force prepared sectionMap
  have cap : FoldedCenterPreparation.SmoothCapRows (Folded.fittedRows moving param) rows :=
    fun band => ⟨(prepared.1 band).1, (prepared.1 band).2.1⟩
  have buffer := bufferAt rows cap (fun band => (prepared.1 band).2.2)
  obtain ⟨forward, values, smooth⟩ := rayMap moving param paramPos tube rows cap buffer
  obtain ⟨imageOpen, read, leftInv, smoothRead⟩ :=
    inverse moving param paramPos tube rows cap buffer forward values smooth
  let chart : FoldedSlabRayCoordinates.Chart param sectionMap :=
    ⟨forward, read, values, smooth, imageOpen, leftInv, smoothRead⟩
  intro time inTime map height solution gate
  obtain ⟨field, agrees⟩ := lift moving dim lower tube cylinder rows cap buffer chart force
    time inTime map height solution gate
  exact carrier param paramPos sectionMap height chart (unit param paramPos sectionMap chart) field agrees gate.1

end Cartan.Glue
