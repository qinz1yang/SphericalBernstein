import Cartan.Spec.physical_distance_weak_bochner
import Cartan.Spec.physical_bochner_signed_coordinate
import Cartan.Spec.physical_bochner_parallel_hessian
import Cartan.Spec.physical_bochner_variational_trace
import Cartan.Spec.physical_bochner_laplacian_bounds
import Cartan.Spec.physical_bochner_gauss_absorption
import Cartan.Spec.closed_submanifold_integrated_bochner

namespace Cartan.Glue

open PhysicalChordGauge PhysicalDistanceBochnerForms

theorem physical_distance_weak_bochner :
    Cartan.Spec.physical_bochner_signed_coordinate →
    Cartan.Spec.physical_bochner_parallel_hessian →
    Cartan.Spec.physical_bochner_variational_trace →
    Cartan.Spec.physical_bochner_laplacian_bounds →
    Cartan.Spec.physical_bochner_gauss_absorption →
    Cartan.Spec.closed_submanifold_integrated_bochner →
    Cartan.Spec.physical_distance_weak_bochner := by
  intro coordinate parallelLeaf variation laplacian gauss integrate
  intro k center normal row tube chamber time height solves gate facts
  let surface := graphSet k center normal height
  obtain ⟨distance, tubeCoord, agrees⟩ := coordinate k center normal height row tube gate
  have leaf := parallelLeaf k center normal distance row tube chamber tubeCoord
  have traces := variation k center normal row tube time height solves gate facts distance tubeCoord leaf
  have small : ∀ point ∈ surface, gaugeEnergy surface distance 160 point ≤ (1 / 2000 : ℝ) ^ 2 := by
    intro point member
    exact (agrees member) ▸ ((facts.gateIff _ (by norm_num)).mp gate point member)
  have lap := laplacian k center normal height distance row tube gate facts.charts tubeCoord leaf traces small
  have remainder := gauss k center normal height distance row tube gate facts.charts tubeCoord leaf traces small
  have driftNonneg : 0 ≤ drift k := by unfold drift; split <;> norm_num
  refine ⟨traces.euclidean, ?_⟩
  simpa only [reaction, show (2 : ℝ) * 160 = 320 by norm_num] using
    integrate (k + 6) (halfDim k) surface distance (energy k center normal height) 160 (traceCap k)
      (drift k) (by norm_num) driftNonneg facts.charts tubeCoord.1 agrees lap remainder

end Cartan.Glue
