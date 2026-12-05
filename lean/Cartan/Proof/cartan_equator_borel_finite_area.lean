import Cartan.Spec.cartan_equator_borel_finite_area
import Cartan.Lib.EquatorLatitudeCompactCharts

namespace Cartan.Proof

/-- The scalar equator is the zero set of a continuous coordinate, hence closed and Borel;
its finite area is the landed `Cartan.EquatorLatitudeArea.equator_area_finite`. -/
theorem cartan_equator_borel_finite_area : Cartan.Spec.cartan_equator_borel_finite_area := by
  intro k
  refine ⟨?_, Cartan.EquatorLatitudeArea.equator_area_finite k⟩
  apply IsClosed.measurableSet
  have hc : Continuous (fun point : Cartan.Sphere (k + 5) =>
      point.val (Fin.natAdd k (Fin.last 5))) := by
    first
      | exact (PiLp.continuous_apply 2 (fun _ => ℝ) _).comp continuous_subtype_val
      | exact (EuclideanSpace.proj (𝕜 := ℝ) (Fin.natAdd k (Fin.last 5))).continuous.comp
          continuous_subtype_val
      | fun_prop
  change IsClosed {point : Cartan.Sphere (k + 5) | point.val (Fin.natAdd k (Fin.last 5)) = 0}
  exact isClosed_eq hc continuous_const

end Cartan.Proof
