import Cartan.Spec.cartan_two_physical_normal_graphs
import Cartan.Spec.cartan_physical_center_signed_tube
import Cartan.Spec.cartan_physical_chamber_metric_and_mass
import Cartan.Spec.cartan_physical_face_index_caps
import Cartan.Spec.cartan_physical_trial_index_planes
import Cartan.Spec.cartan_physical_distance_minimal_graph
import Cartan.Spec.cartan_physical_short_graph_geometry
import Cartan.Proof.round_hypersurface_stationarity_and_jacobi

namespace Cartan.Glue

theorem cartan_two_physical_normal_graphs :
    Cartan.Spec.cartan_physical_center_signed_tube →
    Cartan.Spec.cartan_physical_chamber_metric_and_mass →
    Cartan.Spec.cartan_physical_face_index_caps →
    Cartan.Spec.cartan_physical_trial_index_planes →
    Cartan.Spec.cartan_physical_distance_minimal_graph →
    Cartan.Spec.cartan_physical_short_graph_geometry →
    Cartan.Spec.cartan_two_physical_normal_graphs := by
  intro construct measure faces trials continueGraph geometry dim center small checks
  obtain ⟨normal, tube⟩ := construct dim center small checks.base checks.pairs checks.graph
  have stretch := checks.base.1.1
  have bounds := measure dim center normal small stretch tube checks.graph checks.coefficients checks.mass
  obtain ⟨height, endpoint, short, embedding, image, minimal⟩ := continueGraph dim center normal small tube bounds
    (faces dim center small bounds checks.faces) (trials dim center small stretch bounds checks.trials)
  obtain ⟨symmetry, sides, distinct⟩ := geometry dim center normal height small checks.base checks.graph tube short
  letI : Nonempty (Sphere (dim + 4)) := (NormedSpace.sphere_nonempty.mpr zero_le_one).coe_sort
  have round := Cartan.Proof.round_hypersurface_stationarity_and_jacobi
  have closed := round.2.1 (dim + 4) (Sphere (dim + 4)) endpoint embedding
  refine ⟨endpoint, embedding, (round.1 dim (Set.range endpoint) closed).2 minimal, ?_⟩
  rw [image]
  exact ⟨symmetry, sides, distinct⟩

end Cartan.Glue
