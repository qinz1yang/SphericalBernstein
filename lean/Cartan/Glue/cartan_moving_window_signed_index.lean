import Cartan.Spec.cartan_moving_window_signed_index
import Cartan.Spec.cartan_cylinder_shifted_coefficient_control
import Cartan.Spec.cartan_cylinder_minus_tail_trace
import Cartan.Spec.cartan_cylinder_minus_flux_balance
import Cartan.Spec.cartan_cylinder_schur_face_index
import Cartan.Spec.cartan_cylinder_nodal_lipschitz_plane
import Cartan.Spec.cartan_cylinder_chamber_plane_density

namespace Cartan.Glue

theorem cartan_moving_window_signed_index :
    Cartan.Spec.cartan_cylinder_shifted_coefficient_control →
    Cartan.Spec.cartan_cylinder_minus_tail_trace →
    Cartan.Spec.cartan_cylinder_minus_flux_balance →
    Cartan.Spec.cartan_cylinder_schur_face_index →
    Cartan.Spec.cartan_cylinder_nodal_lipschitz_plane →
    Cartan.Spec.cartan_cylinder_chamber_plane_density →
    Cartan.Spec.cartan_moving_window_signed_index := by
  intro control tails balance faces trials density moving sites chart low high spectral param member
    branch tailChecks matrices
  obtain ⟨minusControl, plusControl⟩ := control moving sites chart low high spectral param member branch
  have paramNonneg : 0 ≤ param := by
    refine le_trans ?_ member.1
    rcases spectral with ⟨index, rfl, _⟩ | ⟨dim, _, dimBound, _, rfl, _⟩
    · positivity
    · have bound : (8 : ℝ) ≤ dim := by exact_mod_cast dimBound
      exact div_nonneg (by norm_num) (by linarith)
  obtain ⟨ref, refNonneg, flux, faceChecks, trialCheck⟩ := matrices
  constructor
  · have indexBound := faces moving param ref high flux paramNonneg refNonneg minusControl faceChecks
    rintro ⟨plane, finite, rank, negative⟩
    apply indexBound
    refine ⟨plane, finite, rank, ?_⟩
    intro test inPlane nonzero
    rw [balance moving param ref high flux paramNonneg refNonneg minusControl test]
    exact lt_of_le_of_lt (tails moving param high paramNonneg member.2 minusControl tailChecks test)
      (div_neg_of_neg_of_pos (by simpa only [neg_div] using negative test inPlane nonzero) (by norm_num))
  · exact density moving param (1/256) paramNonneg plusControl 2
      (trials moving param ref high flux paramNonneg refNonneg plusControl trialCheck)

end Cartan.Glue
