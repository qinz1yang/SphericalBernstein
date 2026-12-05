import Cartan.Spec.cartan_physical_distance_gaussian_gate_improvement
import Cartan.Spec.physical_gaussian_graph_realization
import Cartan.Spec.physical_distance_weak_bochner
import Cartan.Spec.chord_gaussian_weak_heat_rates
import Cartan.Spec.chord_gaussian_diagonal_mass
import Cartan.Spec.chord_gaussian_integrating_factors
import Cartan.Spec.physical_chord_gate_row_arithmetic

namespace Cartan.Glue

open PhysicalChordGauge

theorem cartan_physical_distance_gaussian_gate_improvement :
    Spec.physical_gaussian_graph_realization → Spec.physical_distance_weak_bochner →
    Spec.chord_gaussian_weak_heat_rates → Spec.chord_gaussian_diagonal_mass →
    Spec.chord_gaussian_integrating_factors → Spec.physical_chord_gate_row_arithmetic →
    Spec.cartan_physical_distance_gaussian_gate_improvement := by
  intro realize bochner heat diagonal integrate rows dim center normal row tube chamber time height solves gate mass
  have facts := realize dim center normal height row tube chamber solves.1 gate
  obtain ⟨curvature, weak⟩ := bochner dim center normal row tube chamber time height solves gate facts
  have halfPos : 0 < halfDim dim := by rcases row with rfl | rfl <;> decide
  have driftNonneg : 0 ≤ drift dim := by rcases row with rfl | rfl <;> norm_num [drift]
  have lossNonneg : 0 ≤ reaction dim := by unfold reaction; positivity
  obtain ⟨smallPos, times, budget⟩ := rows dim _ _ row (facts.energyMass.trans_le mass) facts.areaBound
  apply (facts.gateIff _ (by norm_num)).2
  intro anchor member
  have initial := diagonal _ _ _ _ (traceCap dim) halfPos facts.charts facts.continuousEnergy
    (fun point _ => energy_nonneg dim center normal height point) anchor member
  obtain ⟨weightedRate, unitRate⟩ := heat _ _ _ _ _ _ _ halfPos facts.charts curvature
    (facts.continuousEnergy.add continuousOn_const)
    (fun point _ => add_nonneg (energy_nonneg dim center normal height point) (sq_nonneg _))
    lossNonneg driftNonneg weak anchor member
  exact (integrate _ _ _ _ _ _ _ _ _ _ _ _ smallPos times initial weightedRate unitRate).trans budget

end Cartan.Glue
