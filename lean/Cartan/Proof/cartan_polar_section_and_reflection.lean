import Cartan.Glue.cartan_polar_section_and_reflection
import Cartan.Proof.cartan_even_radial_extension
import Cartan.Proof.cartan_chamber_representative
import Cartan.Proof.cartan_smooth_invariant_restriction
import Cartan.Proof.cartan_smooth_wall_even_extension
import Cartan.Proof.cartan_coorientation_side_exchange
import Cartan.Lib.PolarSignedReflectionOrbit

namespace Cartan.Proof

theorem cartan_polar_section_and_reflection : Cartan.Spec.cartan_polar_section_and_reflection :=
  Cartan.Glue.cartan_polar_section_and_reflection
    cartan_even_radial_extension
    cartan_chamber_representative
    (fun _ _ => Cartan.Polar.chamber_signedReflection_orbit)
    cartan_smooth_invariant_restriction
    cartan_smooth_wall_even_extension
    cartan_coorientation_side_exchange

end Cartan.Proof
