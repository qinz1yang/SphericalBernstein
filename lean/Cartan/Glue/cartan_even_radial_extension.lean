import Cartan.Spec.cartan_even_radial_extension
import Cartan.Spec.cartan_unit_interval_parametric_smooth
import Cartan.Spec.cartan_even_radial_division
import Cartan.Spec.cartan_radial_lift_derivative_off_axis
import Cartan.Spec.cartan_radial_lift_derivative_on_axis
import Cartan.Spec.cartan_even_radial_lift_induction

namespace Cartan.Glue

/-- The radial extension follows from the parametric integral, the division identity, the two
derivative formulas of the radial lift, and the induction on the differentiability order. -/
theorem cartan_even_radial_extension :
    Cartan.Spec.cartan_unit_interval_parametric_smooth →
    Cartan.Spec.cartan_even_radial_division →
    Cartan.Spec.cartan_radial_lift_derivative_off_axis →
    Cartan.Spec.cartan_radial_lift_derivative_on_axis →
    Cartan.Spec.cartan_even_radial_lift_induction →
    Cartan.Spec.cartan_even_radial_extension := by
  intro integral division offAxis onAxis induction dim _
  refine induction (division integral) ?_ dim
  intro dim aux field quotient hfield hquot hid axial base
  by_cases h : axial = 0
  · subst h
    simpa using onAxis dim aux field quotient hfield hquot.continuous hid base
  · exact offAxis dim aux field quotient hfield hid axial base h

end Cartan.Glue
