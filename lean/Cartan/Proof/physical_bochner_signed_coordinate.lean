import Cartan.Spec.physical_bochner_signed_coordinate
import Cartan.Lib.PhysicalSignedTubeNormalProjection
import Cartan.Lib.PhysicalFiniteSlabGradient
import Cartan.Lib.PhysicalSlabGaugeSamples

open Set

namespace Cartan.Proof

open PhysicalSignedTube PhysicalDistanceHomotopy PhysicalChordGauge PhysicalDistanceBochnerForms

theorem physical_bochner_signed_coordinate : Cartan.Spec.physical_bochner_signed_coordinate := by
  intro dim center normal height dimension tube gate
  have : NeZero dim := ⟨by omega⟩
  obtain ⟨base, embedded, covers, _, smooth, injective, rank⟩ := tube.parametrization
  have frame := PhysicalSignedTubeNormalProjection.normal_embedding tube embedded covers smooth
  obtain ⟨distance, coordinate⟩ := PhysicalFiniteSlabGradient.exists_coordinate frame covers rank injective
  refine ⟨distance, coordinate, ?_⟩
  have small {point} (member : point ∈ Round.inSpace (surface dim center)) : |height point| < 1 / 4096 := by
    linarith [gate.1 point member]
  intro point member
  rw [graphSet, PhysicalShortGraphSymmetry.graph_vectors tube] at member
  obtain ⟨foot, inside, rfl⟩ := member
  obtain ⟨value, gradientEq⟩ := coordinate.2 foot inside (height foot) (small inside)
  rw [PhysicalSlabGaugeSamples.energy_plot tube (fun _ hp => (small hp).trans (by norm_num)) inside]
  unfold gaugeEnergy tangentialGradient
  rw [gradientEq, value]

end Cartan.Proof
