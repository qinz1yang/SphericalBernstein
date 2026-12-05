import Cartan.Glue.cartan_moving_forcing_from_nodes
import Cartan.Glue.cartan_moving_forcing_quarter_trace_gradient
import Cartan.Proof.cartan_moving_forcing_quarter_energy
import Cartan.Proof.cartan_moving_forcing_physical_energy
import Cartan.Proof.cartan_moving_forcing_physical_trace_gradient
import Cartan.Proof.cartan_quarter_trace_divider_regular
import Cartan.Proof.cartan_quarter_frozen_trace_ellipse
import Cartan.Proof.cartan_quarter_frozen_trace_real_comparison
import Cartan.Proof.cartan_quarter_trace_nodal_roots
import Cartan.Proof.cartan_quarter_trace_lobatto_sampling
import Cartan.Lib.MovingCofactorRealSlice

namespace Cartan.Proof

private theorem full_chamber_jets : Spec.cartan_quarter_trace_numerator_jets := by
  intro data _ chart radial angular inside
  refine ⟨?_, MovingCofactorJets.numerator_entire (pair := (radial, angular)) chart inside,
    MovingCofactorJets.numerator_deriv_entire (pair := (radial, angular)) chart inside,
    fun sample => MovingCofactorRealSlice.numerator_real data sample radial angular⟩
  intro param
  have smooth := MovingCofactorJets.numerator_smooth (point := (param, radial, angular)) chart inside
  exact (smooth.differentiableAt (by norm_num)).comp (f := fun pair : ℝ × ℝ => (param, pair)) (radial, angular)
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) param (radial, angular)).differentiableAt

theorem cartan_moving_forcing_from_nodes : Cartan.Spec.cartan_moving_forcing_from_nodes :=
  Glue.cartan_moving_forcing_from_nodes cartan_moving_forcing_quarter_energy
    (Glue.cartan_moving_forcing_quarter_trace_gradient full_chamber_jets cartan_quarter_trace_divider_regular
      cartan_quarter_frozen_trace_ellipse cartan_quarter_frozen_trace_real_comparison
      cartan_quarter_trace_nodal_roots cartan_quarter_trace_lobatto_sampling)
    cartan_moving_forcing_physical_energy cartan_moving_forcing_physical_trace_gradient

end Cartan.Proof
