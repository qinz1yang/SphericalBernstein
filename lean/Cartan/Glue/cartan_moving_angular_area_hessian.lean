import Cartan.Spec.cartan_moving_angular_area_hessian
import Cartan.Spec.angular_graph_density_factorization
import Cartan.Spec.angular_parallel_slice_area_jet
import Cartan.Spec.angular_parallel_transport_jet
import Cartan.Spec.angular_graph_density_second_derivative
import Cartan.Spec.angular_graph_density_regularity_support
import Cartan.Spec.compact_weighted_density_second_derivative

namespace Cartan.Glue

theorem cartan_moving_angular_area_hessian :
    Cartan.Spec.angular_graph_density_factorization →
    Cartan.Spec.angular_parallel_slice_area_jet →
    Cartan.Spec.angular_parallel_transport_jet →
    Cartan.Spec.angular_graph_density_second_derivative →
    Cartan.Spec.angular_graph_density_regularity_support →
    Cartan.Spec.compact_weighted_density_second_derivative →
    Cartan.Spec.cartan_moving_angular_area_hessian := by
  intro factorization sliceJet transportJet pointwise regularity integrate
  intro dim _ domain position normal weight height domainOpen family weightContinuous heightSmooth
  intro compactHeight supportInside
  obtain ⟨smoothDensity, fixedOutside⟩ :=
    regularity dim domain position normal height domainOpen family heightSmooth
  have fiberDerivative := pointwise factorization sliceJet transportJet dim domain position normal height
    domainOpen family heightSmooth
  have integrated :=
    integrate dim domain (tsupport height) (Cartan.Angular.GraphArea.graphDensity position normal height)
      weight (Cartan.Angular.coefficient position normal height) domainOpen compactHeight supportInside
      weightContinuous smoothDensity fixedOutside fiberDerivative
  simp only [Cartan.Angular.GraphArea.graphDensity_zero] at integrated
  have areaFormula : Cartan.Angular.areaChange domain position normal weight height =
      fun amplitude => MeasureTheory.integral (MeasureTheory.volume.restrict domain) (fun point =>
        weight point.1 * (Cartan.Angular.GraphArea.graphDensity position normal height point amplitude -
          Cartan.Angular.productArea position point)) := by
    funext amplitude
    rfl
  rw [areaFormula]
  exact integrated

end Cartan.Glue
