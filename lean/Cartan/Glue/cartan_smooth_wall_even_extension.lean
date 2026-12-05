import Cartan.Spec.cartan_smooth_wall_even_extension
import Cartan.Spec.cartan_section_spectral_readout
import Cartan.Spec.cartan_section_rapid_polynomial_approximation
import Cartan.Spec.cartan_wall_average_polynomial_approximants
import Cartan.Spec.cartan_trace_lift_preserves_polynomial_degree
import Cartan.Spec.cartan_polynomial_derivative_bound_on_balls
import Cartan.Spec.cartan_rapid_polynomial_limit_smooth

namespace Cartan.Glue

theorem cartan_smooth_wall_even_extension :
    Cartan.Spec.cartan_section_spectral_readout →
    Cartan.Spec.cartan_section_rapid_polynomial_approximation →
    Cartan.Spec.cartan_wall_average_polynomial_approximants →
    Cartan.Spec.cartan_trace_lift_preserves_polynomial_degree →
    Cartan.Spec.cartan_polynomial_derivative_bound_on_balls →
    Cartan.Spec.cartan_rapid_polynomial_limit_smooth →
    Cartan.Spec.cartan_smooth_wall_even_extension := by
  intro readout approximate average lift estimate smooth dim dim_pos restricted hypotheses
  obtain ⟨norm_eq, invariant, on_section⟩ := readout dim dim_pos
  let field := fun point => restricted (Cartan.Polar.spectralSection dim point)
  refine ⟨field, smooth estimate (dim + 6) field ?_, ?_, ?_⟩
  · intro radius radius_pos
    obtain ⟨polys, rapid⟩ := approximate restricted hypotheses.1 radius radius_pos
    obtain ⟨averaged, bounded, symmetric⟩ := average restricted radius polys hypotheses.2 rapid
    choose lifted degree values using fun index => lift dim (averaged index) (symmetric index)
    refine ⟨lifted, fun index => (degree index).trans (bounded.1 index), ?_⟩
    intro order
    obtain ⟨bound, nonneg, error⟩ := bounded.2 order
    refine ⟨bound, nonneg, ?_⟩
    intro index point inside
    rw [values index point]
    exact error index _ ((norm_eq point).le.trans inside)
  · intro rotation orthogonal point
    exact congrArg restricted (invariant rotation orthogonal point)
  · intro coord
    obtain ⟨perm, sign, allowed, reordered⟩ := on_section coord
    exact (congrArg restricted reordered).trans (hypotheses.2 coord perm sign allowed)

end Cartan.Glue
