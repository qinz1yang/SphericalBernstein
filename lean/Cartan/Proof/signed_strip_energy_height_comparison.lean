import Cartan.Glue.signed_strip_energy_height_comparison
import Cartan.Proof.angular_energy_bracketing_slices
import Cartan.Proof.angular_seam_slice_height
import Cartan.Proof.compact_signed_strip_quadratic_comparison
import Cartan.Lib.CylinderRegularLevelMaximum
import Cartan.Lib.CylinderQuadraticContact
import Cartan.Lib.RadialStripTimeBuffer
import Cartan.Lib.RadialStripWeightBounds

namespace Cartan.Proof

open Cartan.AngularCylinder

theorem signed_strip_energy_height_comparison : Cartan.Spec.signed_strip_energy_height_comparison := by
  apply Cartan.Glue.signed_strip_energy_height_comparison _ angular_energy_bracketing_slices
    angular_seam_slice_height _ _ compact_signed_strip_quadratic_comparison
  · intro param hp
    refine ⟨?_, continuousOn_radialWeight_buffer hp.1, fun time ht =>
      ⟨radialWeight_buffer_lower hp ht, radialDrift_buffer_le hp.1 ht⟩,
      fun _ hc _ _ hw => coreTime_buffer hp hc hw⟩
    rw [timeStrip_eq_Icc hp.1 (by norm_num) (by norm_num)]
    exact isCompact_Icc
  · intro size dim graph field drift point hp hn smooth maximum
    exact level_maximum_trace hp hn smooth maximum
  · intro size dim graph point drift speed curvature force center width sign scale hp hn hslope hspeed
      hhess hmean hdrift slow curv hforce window hsign hs critical nonpos
    exact quadratic_contact_bound hp hn hslope hspeed hhess hmean hdrift slow curv hforce window hsign hs critical nonpos

end Cartan.Proof
