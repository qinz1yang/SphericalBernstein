import Cartan.Spec.cartan_physical_signed_graph_frame
import Cartan.Lib.PhysicalGraphClosedPairing

noncomputable section

open Set Manifold
open scoped ContDiff Manifold

namespace Cartan.Proof

open PhysicalTubeTransfer PhysicalGraphHeight PhysicalTubeGraphEmbedding PhysicalTubeDefiningFunction PhysicalTubeGradientNormal
  PhysicalFrameOrbitTransport PhysicalGraphMeridianFrame PhysicalGraphClosedPairing

theorem cartan_physical_signed_graph_frame : Cartan.Spec.cartan_physical_signed_graph_frame := by
  intro dim center base baseNormal dimensions bounds checked frame tube
  have positive : 0 < dim := by rcases dimensions with rfl | rfl <;> decide
  let : NeZero dim := ⟨positive.ne'⟩
  have smooth : ContMDiff (𝓡 (dim+4)) 𝓘(ℝ, ℝ) 4 (@height dim center) := (height_smooth bounds).of_le (by norm_num)
  have small (source : Sphere (dim+4)) := (height_bound positive bounds checked source).trans_lt height_lt_radius
  obtain ⟨level, data⟩ := exists_level frame.toNormalEmbedding tube smooth
  have embedding := normal_embedding frame.toNormalEmbedding tube data smooth small
  have samples := graph_samples frame bounds
  have imageEq : range (PhysicalGraphMeridianFrame.graph frame) = PhysicalSignedTube.surface dim center :=
    PhysicalGraphSampling.image_of_samples positive samples
  refine ⟨PhysicalGraphMeridianFrame.graph frame, field level, ?_, ?_⟩
  · refine ⟨embedding, imageEq, samples, FoldedOrbitSymmetries.orbit_invariant dim (physicalPoint center),
      PhysicalGraphSampling.reflected_image dim center, ?_, ?_, ?_⟩
    · intro rotation orthogonal point inside
      rw [← imageEq] at inside
      obtain ⟨_, ⟨source, rfl⟩, rfl⟩ := inside
      exact rotate_on_graph frame bounds data small source rotation orthogonal
    · intro point inside
      rw [← imageEq] at inside
      obtain ⟨_, ⟨source, rfl⟩, rfl⟩ := inside
      exact reflect_on_graph frame bounds data small source
    · intro beta label member axis unit
      exact section_normal frame bounds data small checked member axis unit
  · intro source
    exact ⟨height center source, height_bound positive bounds checked source, rfl, paired_bound frame bounds data small checked tube source⟩

end Cartan.Proof
