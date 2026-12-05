import Cartan.Spec.cartan_physical_distance_minimal_graph
import Cartan.Spec.cartan_physical_distance_mass_gap_l2
import Cartan.Spec.cartan_physical_distance_energy_gap_kernel
import Cartan.Spec.cartan_physical_distance_gaussian_gate_improvement
import Cartan.Spec.cartan_physical_distance_local_parameter_openness
import Cartan.Spec.cartan_physical_distance_closed_parameter_set
import Cartan.Spec.cartan_physical_distance_terminal_graph_regularity

namespace Cartan.Glue

open PhysicalDistanceHomotopy

theorem cartan_physical_distance_minimal_graph :
    Cartan.Spec.cartan_physical_distance_mass_gap_l2 →
    Cartan.Spec.cartan_physical_distance_energy_gap_kernel →
    Cartan.Spec.cartan_physical_distance_gaussian_gate_improvement →
    Cartan.Spec.cartan_physical_distance_local_parameter_openness →
    Cartan.Spec.cartan_physical_distance_closed_parameter_set →
    Cartan.Spec.cartan_physical_distance_terminal_graph_regularity →
    Cartan.Spec.cartan_physical_distance_minimal_graph := by
  intro mass kernel improve localStep compactStep realize dim center normal small tube bounds upper lower
  have gain (time : Set.Icc (0 : ℝ) 1) (height : Height dim)
      (solution : Solves dim center time height) (gate : Gate dim center height (1 / 2000)) :=
    improve dim center normal small tube bounds time height solution gate
      (mass dim center normal small tube bounds upper.1 lower.1 time height solution gate)
  obtain ⟨seed, closed⟩ := compactStep dim center normal small tube bounds
  have clopen : IsClopen (parameters dim center) := by
    refine ⟨closed, subset_interior_iff_isOpen.mp ?_⟩
    rintro time ⟨height, solution, gate⟩
    exact localStep dim center normal small tube bounds time height solution (gain time height solution gate)
      (kernel dim center normal small tube bounds upper.2 lower.2 height solution.1 gate)
  letI : PreconnectedSpace (Set.Icc (0 : ℝ) 1) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let last : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  have reached : last ∈ parameters dim center := clopen.eq_univ ⟨_, seed⟩ ▸ Set.mem_univ last
  obtain ⟨height, solution, gate⟩ := reached
  obtain ⟨endpoint, embedding, image, minimal⟩ := realize dim center normal small tube bounds height solution gate
  refine ⟨height, endpoint, ⟨solution.1.regular.continuous.continuousOn, ?_, solution.1.rotated,
    solution.1.reflected⟩, embedding, image, minimal⟩
  intro point member
  linarith [(gain last height solution gate).1 point member]

end Cartan.Glue
