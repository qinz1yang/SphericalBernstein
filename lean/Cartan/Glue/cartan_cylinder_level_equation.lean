import Cartan.Spec.cartan_cylinder_level_equation
import Cartan.Spec.cylinder_band_coordinate_geometry
import Cartan.Spec.cylinder_positive_scale_identities
import Cartan.Spec.cylinder_gaussian_coefficient_extension
import Cartan.Spec.cylinder_level_and_lift_charts
import Cartan.Spec.cylinder_quotient_level_trace
import Cartan.Spec.cylinder_lift_weighted_mean

namespace Cartan.Glue

theorem cartan_cylinder_level_equation :
    Cartan.Spec.cylinder_band_coordinate_geometry →
    Cartan.Spec.cylinder_positive_scale_identities →
    Cartan.Spec.cylinder_gaussian_coefficient_extension →
    Cartan.Spec.cylinder_level_and_lift_charts →
    Cartan.Spec.cylinder_quotient_level_trace →
    Cartan.Spec.cylinder_lift_weighted_mean →
    Cartan.Spec.cartan_cylinder_level_equation := by
  intro coordinates scaling gaussian charts quotientTrace liftedMean
  refine ⟨gaussian, ?_⟩
  intro k hk
  have band := coordinates k hk
  refine ⟨band, scaling k hk, ?_⟩
  intro domain equation isOpenDomain smoothEquation gradientNe
  obtain ⟨baseRegular, liftRegular⟩ := charts k hk band domain equation isOpenDomain smoothEquation gradientNe
  have weighted := liftedMean k hk band domain equation isOpenDomain smoothEquation gradientNe baseRegular liftRegular
  have traceAt := quotientTrace domain equation isOpenDomain smoothEquation
  refine ⟨liftRegular, weighted.trans ?_⟩
  constructor
  · intro curvature point hpoint
    obtain ⟨patch, atPoint⟩ := baseRegular point hpoint
    obtain ⟨meanEq, axialEq⟩ := traceAt point hpoint (gradientNe point hpoint) patch atPoint
    have eqAtPoint := curvature point hpoint patch atPoint
    rw [meanEq, axialEq] at eqAtPoint
    linarith only [eqAtPoint]
  · intro residual point hpoint patch atPoint
    obtain ⟨meanEq, axialEq⟩ := traceAt point hpoint (gradientNe point hpoint) patch atPoint
    rw [meanEq, axialEq]
    linarith only [residual point hpoint]

end Cartan.Glue
