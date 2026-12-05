import Cartan.Spec.physical_gaussian_graph_realization
import Cartan.Spec.physical_slab_graph_closed_charts
import Cartan.Spec.physical_slab_graph_energy_continuous
import Cartan.Spec.physical_slab_graph_principal_faces
import Cartan.Spec.physical_slab_graph_energy_profile
import Cartan.Spec.physical_slab_graph_profile_integral
import Cartan.Spec.physical_gated_chamber_graph_area_cap

namespace Cartan.Glue

open PhysicalChordGauge PhysicalDistanceHomotopy PhysicalGraphChamberProfile PhysicalSignedTube

theorem physical_gaussian_graph_realization :
    Spec.physical_slab_graph_closed_charts → Spec.physical_slab_graph_energy_continuous →
    Spec.physical_slab_graph_principal_faces → Spec.physical_slab_graph_energy_profile →
    Spec.physical_slab_graph_profile_integral → Spec.physical_gated_chamber_graph_area_cap →
    Spec.physical_gaussian_graph_realization := by
  intro charts continuity faces profile integral cap k center normal height row tube bounds signed gated
  have short : ∀ base ∈ Round.inSpace (surface k center), |height base| < 1 / 1024 := by
    intro base member
    linarith only [gated.1 base member]
  have areaFor (other : Height k) (regular : SignedC2 k center other)
      (inside : ∀ base ∈ Round.inSpace (surface k center), |other base| < 1 / 1024) :
      (areaMeasure (halfDim k) (graphSet k center normal other)).real Set.univ = graphArea k center other := by
    have chart := charts k center normal other row tube regular.regular inside
    have nullFaces := (faces k center normal other row tube regular inside).2
    have equality := integral k center normal other row tube bounds regular inside chart nullFaces
      (fun _ => (1 : ℝ)) (fun _ _ => (1 : ℝ)) continuousOn_const (hasProfile_const k _ 1)
    simpa only [MeasureTheory.integral_const, smul_eq_mul, mul_one, graphArea] using equality
  have chart := charts k center normal height row tube signed.regular short
  have continuous := continuity k center normal height tube signed.regular.continuous.continuousOn short chart
  have strata := faces k center normal height row tube signed short
  have reads := profile k center normal height row tube bounds signed short chart
  exact ⟨chart, continuous,
    integral k center normal height row tube bounds signed short chart strata.2 _ _ continuous reads,
    (areaFor height signed short).trans_le (cap k center normal height row tube bounds signed gated),
    areaFor, gate_iff_of_profile tube short continuous strata.1 reads⟩

end Cartan.Glue
