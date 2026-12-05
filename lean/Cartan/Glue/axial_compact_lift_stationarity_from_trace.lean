import Cartan.Spec.axial_compact_lift_stationarity_from_trace
import Cartan.Spec.axial_lift_as_fiber_image
import Cartan.Spec.axial_fiber_image_nonempty_compact
import Cartan.Spec.axial_positive_fiber_image_dense
import Cartan.Spec.axial_oriented_trace_zero_iff_force_zero
import Cartan.Spec.round_patch_zero_mean_all_normals
import Cartan.Spec.round_minimal_of_dense_patch_tests

namespace Cartan.Glue

theorem axial_compact_lift_stationarity_from_trace :
    Cartan.Spec.axial_lift_as_fiber_image →
    Cartan.Spec.axial_fiber_image_nonempty_compact →
    Cartan.Spec.axial_positive_fiber_image_dense →
    Cartan.Spec.axial_oriented_trace_zero_iff_force_zero →
    Cartan.Spec.round_patch_zero_mean_all_normals →
    Cartan.Spec.round_minimal_of_dense_patch_tests →
    Cartan.Spec.axial_compact_lift_stationarity_from_trace := by
  intro fiberImage compactImage denseImage oriented allNormals denseTests criterion dim admissible
    surface normal reflected regular trace nonempty compact
  have imageEq := fiberImage dim admissible surface
  obtain ⟨liftNonempty, liftCompact⟩ :=
    compactImage dim admissible surface reflected.2.2.1 nonempty compact imageEq
  have realize : ∀ point ∈ Axial.positivePart surface, ∀ direction : Round.Space dim,
      ‖direction‖ = 1 → Axial.liftPoint (Axial.parameter dim) point direction ∈
        Round.inSpace (Axial.lift dim surface) := by
    intro point positive direction unitDirection
    rw [imageEq]
    exact ⟨point, ⟨positive.1, positive.2.le⟩, direction, unitDirection, rfl⟩
  have test := oriented dim admissible surface normal reflected trace
  refine (criterion dim _ ⟨liftNonempty, liftCompact, regular⟩).trans ⟨?_, ?_⟩
  · intro minimal point positive
    let direction := Round.axis (⟨0, by omega⟩ : Fin dim)
    have unitDirection : ‖direction‖ = 1 := by simp [direction, Round.axis, EuclideanSpace.norm_single]
    obtain ⟨target, atTarget⟩ := regular _ (realize point positive direction unitDirection)
    obtain ⟨normalAt, zeroIff⟩ := test point positive direction unitDirection target atTarget
    exact zeroIff.mp (minimal _ target atTarget _ normalAt)
  · intro forceZero
    refine denseTests (dim + 4) _ _ ?_ (denseImage dim admissible surface regular) ?_
    · rintro _ ⟨point, positive, direction, unitDirection, rfl⟩
      exact realize point positive direction unitDirection
    · rintro _ ⟨point, positive, direction, unitDirection, rfl⟩ target atTarget
      obtain ⟨normalAt, zeroIff⟩ := test point positive direction unitDirection target atTarget
      exact allNormals (dim + 4) _ _ target atTarget _ normalAt (zeroIff.mpr (forceZero point positive))

end Cartan.Glue
