import Cartan.Spec.physical_bochner_signed_coordinate
import Cartan.Spec.physical_bochner_tube_normal_embedding
import Cartan.Spec.round_finite_signed_coordinate_extension
import Cartan.Spec.round_finite_signed_coordinate_gradient
import Cartan.Spec.physical_bochner_tube_coordinate_energy

namespace Cartan.Glue

theorem physical_bochner_signed_coordinate :
    Cartan.Spec.physical_bochner_tube_normal_embedding →
    Cartan.Spec.round_finite_signed_coordinate_extension →
    Cartan.Spec.round_finite_signed_coordinate_gradient →
    Cartan.Spec.physical_bochner_tube_coordinate_energy →
    Cartan.Spec.physical_bochner_signed_coordinate := by
  intro normalEmbedding extend gradientOn identifyEnergy k center normal height dimension tube gate
  obtain ⟨base, embedding, image, injective, rank⟩ := normalEmbedding k center normal dimension tube
  obtain ⟨distance, smooth, collar⟩ := extend k base normal embedding injective rank
  have coordinate : Cartan.PhysicalDistanceBochnerForms.TubeCoordinate k center normal distance := by
    refine ⟨smooth, ?_⟩
    intro point membership angle small
    change point ∈ Subtype.val '' Cartan.PhysicalSignedTube.surface k center at membership
    obtain ⟨target, targetMem, rfl⟩ := membership
    rw [← image] at targetMem
    obtain ⟨foot, rfl⟩ := targetMem
    constructor
    · simpa [Cartan.PhysicalSignedTube.rayMap] using
        (collar foot angle 1 small (by norm_num) (by norm_num))
    · exact gradientOn k base normal distance embedding rank smooth collar foot angle small
  exact ⟨distance, coordinate, identifyEnergy k center normal height distance tube gate coordinate⟩

end Cartan.Glue
