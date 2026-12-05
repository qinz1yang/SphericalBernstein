import Cartan.Spec.folded_core_slab_parallel_trace
import Cartan.Spec.folded_slab_fitted_force_margin
import Cartan.Spec.folded_slab_weighted_center_stability
import Cartan.Spec.folded_slab_zero_ray_conversion
import Cartan.Spec.folded_slab_regular_ray_increment
import Cartan.Spec.folded_slab_prepared_tube_level
import Cartan.Spec.folded_slab_signed_ray_closure

namespace Cartan.Glue

open FoldedSlabTraceCoordinates

theorem folded_core_slab_parallel_trace :
    Cartan.Spec.folded_slab_fitted_force_margin → Cartan.Spec.folded_slab_weighted_center_stability →
    Cartan.Spec.folded_slab_zero_ray_conversion → Cartan.Spec.folded_slab_regular_ray_increment →
    Cartan.Spec.folded_slab_prepared_tube_level → Cartan.Spec.folded_slab_signed_ray_closure →
    Cartan.Spec.folded_core_slab_parallel_trace := by
  intro fitted stability conversion increment coefficient closure moving dim dimension param compact tube cylinder
  obtain ⟨bound, margin, fittedAt⟩ := fitted moving dim dimension compact tube cylinder
  obtain ⟨cutoff, cutoffPos, common⟩ :=
    (stability moving dim dimension tube cylinder _ (sub_pos.mpr margin)).and <|
    (conversion moving dim dimension tube cylinder).and <|
    (increment moving dim dimension tube cylinder).and <|
    (coefficient moving dim dimension tube cylinder).and (closure moving dim dimension tube cylinder)
  refine ⟨cutoff, cutoffPos, ?_⟩
  intro rows force prepared sectionMap height heightBound graph model point member
  obtain ⟨closeAt, convertAt, incrementAt, levelAt, extendAt⟩ := common rows force prepared
  obtain ⟨logq, radial, label, valid, rotation, rfl⟩ := model.covers point member
  have gate := heightBound logq label valid
  rw [(model.atHeight radial valid gate rotation).2]
  apply extendAt height graph model logq radial (height logq label) _ gate _ label valid rotation
  intro angle interior amplitude sameSize frame
  have small := sameSize.trans_le gate
  have fittedBound := fittedAt logq radial angle interior
  have near := closeAt logq radial angle interior
  let actual := weightedCenter dim param sectionMap logq angle
  let reference := weightedCenter dim param (Folded.roundSection moving (Folded.fittedRows moving param)) logq angle
  have centerBound : |actual| ≤ 1 / 2 ^ 30 := calc
    |actual| = |(actual - reference) + reference| := by rw [sub_add_cancel]
    _ ≤ |actual - reference| + |reference| := abs_add_le _ _
    _ ≤ (1 / 2 ^ 30 - bound) + bound := add_le_add near fittedBound
    _ = _ := sub_add_cancel _ _
  rw [incrementAt height graph model logq radial angle interior amplitude small frame]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rwa [convertAt height graph model logq radial angle interior frame]
  · rw [abs_mul, mul_comm (97 : ℝ), ← sameSize]
    exact mul_le_mul_of_nonneg_left (levelAt logq radial angle interior amplitude small) (abs_nonneg _)

end Cartan.Glue
