import Cartan.Spec.cartan_signed_variation_excludes_equator
import Cartan.Spec.cartan_invariant_hyperplane_normal_sign
import Cartan.Spec.cartan_normal_sign_forces_scalar_equator
import Cartan.Spec.cartan_signed_equator_deformation_normal_graph
import Cartan.Spec.cartan_equator_graph_area_second_derivative
import Cartan.Spec.cartan_meridian_seam_weighted_poincare
import Cartan.Spec.cartan_equator_jacobi_from_meridian_poincare

namespace Cartan.Glue

theorem cartan_signed_variation_excludes_equator :
    Cartan.Spec.cartan_invariant_hyperplane_normal_sign →
    Cartan.Spec.cartan_normal_sign_forces_scalar_equator →
    Cartan.Spec.cartan_signed_equator_deformation_normal_graph →
    Cartan.Spec.cartan_equator_graph_area_second_derivative →
    Cartan.Spec.cartan_meridian_seam_weighted_poincare →
    Cartan.Spec.cartan_equator_jacobi_from_meridian_poincare →
    Cartan.Spec.cartan_signed_variation_excludes_equator := by
  intro normalSign scalarEquator signedGraph graphHessian seamGap jacobiBound k hk surface invariant
  have classify : Cartan.greatSphere surface → surface = Cartan.Polar.equator k := by
    rintro ⟨normal, nonzero, rfl⟩
    exact scalarEquator k hk normal nonzero (normalSign k normal nonzero invariant)
  refine ⟨classify, ?_⟩
  intro _ _ _ negative great
  rw [classify great] at negative
  obtain ⟨family, signed, value, below, actualDerivative⟩ := negative
  obtain ⟨height, initial, smooth, test, sameSurface⟩ := signedGraph k family signed
  have sameArea := sameSurface.fun_comp (fun moved => (Cartan.area (dim := k) moved).toReal)
  have sameValue := actualDerivative.unique
    ((graphHessian k height initial smooth).congr_of_eventuallyEq sameArea.deriv)
  exact (not_lt_of_ge (jacobiBound seamGap k hk _ test)) (sameValue ▸ below)

end Cartan.Glue
