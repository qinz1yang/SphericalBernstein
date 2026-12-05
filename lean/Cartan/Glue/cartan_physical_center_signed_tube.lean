import Cartan.Spec.cartan_physical_center_signed_tube
import Cartan.Spec.cartan_physical_folded_base_frame
import Cartan.Spec.cartan_physical_ordered_base_support
import Cartan.Spec.cartan_physical_base_tube_coordinates
import Cartan.Spec.cartan_physical_signed_graph_frame
import Cartan.Spec.cartan_physical_offset_full_rank
import Cartan.Spec.round_transverse_small_graph_tube_injective

namespace Cartan.Glue

theorem cartan_physical_center_signed_tube :
    Cartan.Spec.cartan_physical_folded_base_frame →
    Cartan.Spec.cartan_physical_ordered_base_support →
    Cartan.Spec.cartan_physical_base_tube_coordinates →
    Cartan.Spec.cartan_physical_signed_graph_frame →
    Cartan.Spec.cartan_physical_offset_full_rank →
    Cartan.Spec.round_transverse_small_graph_tube_injective →
    Cartan.Spec.cartan_physical_center_signed_tube := by
  intro buildBase boundChords buildCoordinates buildCenter boundRank transfer dim center small baseBounds baseChord physicalBounds
  obtain ⟨base, baseNormal, baseFrame⟩ := buildBase dim center small baseBounds
  have support := boundChords dim center base baseNormal small baseBounds baseChord baseFrame
  have coordinates := buildCoordinates dim center base baseNormal small baseBounds baseFrame support
  obtain ⟨parametrize, normal, centerFrame, graph⟩ :=
    buildCenter dim center base baseNormal small baseBounds physicalBounds baseFrame coordinates
  have rank := boundRank dim center parametrize normal small physicalBounds centerFrame
  have injective := transfer dim base baseNormal parametrize normal baseFrame.toNormalEmbedding
    baseFrame.curvature coordinates centerFrame.toNormalEmbedding graph rank
  refine ⟨normal, centerFrame.invariantImage, centerFrame.reflectedImage, ?_, centerFrame.rotatedNormal,
    centerFrame.reflectedNormal, centerFrame.sectionNormal, parametrize, centerFrame.embedded, centerFrame.image,
    centerFrame.pointSamples, centerFrame.smoothNormal, injective, rank⟩
  rw [← centerFrame.image]
  exact centerFrame.unit

end Cartan.Glue
