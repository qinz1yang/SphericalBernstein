import Cartan.Spec.cartan_physical_distance_terminal_graph_regularity
import Cartan.Lib.TerminalGraphRegularityCriterion
import Cartan.Lib.MinimalConeSphereRegularity

noncomputable section

open Set

namespace Cartan.Proof

theorem cartan_physical_distance_terminal_graph_regularity : Cartan.Spec.cartan_physical_distance_terminal_graph_regularity := by
  intro dim center normal small tube bounds height solves gate
  let _ : NeZero dim := ⟨by omega⟩
  apply (TerminalGraphRegularityCriterion.endpoint_iff_regular small tube bounds solves gate).mpr
  obtain ⟨position, embedding, same⟩ := PhysicalTubeHeightEmbedding.exists_embedding_of_gated_solution tube solves gate
  have dense := TerminalPhysicalGraphMinimality.principal_closure tube solves.1
  have frames := TerminalPhysicalGraphMinimality.frame_on_principal small tube bounds solves gate
  rw [← same] at dense frames ⊢
  exact MinimalConeSphereRegularity.regular_of_dense_frames embedding (dense ▸ subset_closure) dense.ge frames

end Cartan.Proof
