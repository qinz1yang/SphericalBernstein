import Cartan.Lib.FoldedEndpointSignedGraph
import Cartan.Lib.FoldedEndpointBindingLimit
import Cartan.Lib.RoundReflectionNormalSign
import Cartan.Lib.RoundSphereNormalCover
import Cartan.Proof.cartan_coorientation_side_exchange

noncomputable section

open Set

namespace Cartan.FoldedEndpointSideExchange

open Folded SharpContinuation

theorem solution_symmetry (data : MovingData) (rows : BandRows) {dim : ℕ} (lower : 2 ≤ dim)
    {map height force time} (solution : Solution dim (roundSection data rows) force time map height) :
    invariant (range map) ∧ exchangesSides (range map) := by
  refine ⟨FoldedEndpointOrbitClosure.solution_invariant solution, ?_⟩
  have positive : 0 < parameter dim := by
    have large : (1 : ℝ) < dim := by exact_mod_cast (show 1 < dim by omega)
    exact div_pos (by norm_num) (sub_pos.mpr large)
  have preserved : sigma '' range map = range map := by
    rw [solution.image]
    exact FoldedEndpointOrbitClosure.reflection_closure dim _
      (FoldedEndpointSignedGraph.graph_reflect data rows _ solution.odd)
  have contains (point : Sphere (dim + 5)) (fixed : sigma point = point) : point ∈ range map := by
    rw [solution.image]
    exact FoldedEndpointBindingLimit.fixed_in_graph data rows positive solution.odd point fixed
  let : SimplyConnectedSpace (Sphere (dim + 4)) := RoundTopology.simplyConnectedSpace_sphere_of_two_le (by omega)
  have closed := RoundVar.closedSurface_of_embedding _ _ map solution.embedding
  have connected := isConnected_range solution.embedding.isEmbedding.continuous
  obtain ⟨normal, cont, unit⟩ := RoundSphereNormalCover.sphere_embedding_normal (dim := dim + 4)
    (by omega) map solution.embedding
  exact Proof.cartan_coorientation_side_exchange dim (by omega) (range map) normal closed connected preserved unit
    (RoundReflectionNormalSign.normal_reverses closed connected preserved cont unit contains
      (FoldedReflectionBinding.exists_fixed dim (by omega)))

end Cartan.FoldedEndpointSideExchange
