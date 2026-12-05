import Cartan.Spec.folded_gate_binding_polar_disk_projection
import Cartan.Spec.binding_polar_log_label_gate_rates
import Cartan.Spec.binding_polar_signed_meridian_chords
import Cartan.Spec.binding_polar_meridian_norm_and_walls
import Cartan.Spec.binding_polar_weyl_lipschitz_lift
import Cartan.Spec.binding_polar_punctured_sample_orbits
import Cartan.Spec.binding_polar_orbit_closure_at_zero
import Cartan.Proof.cartan_folded_binding_polar_meridian

namespace Cartan.Glue

open Set Metric Folded SharpContinuation BindingPolarChamber

theorem folded_gate_binding_polar_disk_projection :
    Cartan.Spec.binding_polar_log_label_gate_rates →
    Cartan.Spec.binding_polar_signed_meridian_chords →
    Cartan.Spec.binding_polar_meridian_norm_and_walls →
    Cartan.Spec.binding_polar_weyl_lipschitz_lift →
    Cartan.Spec.binding_polar_punctured_sample_orbits →
    Cartan.Spec.binding_polar_orbit_closure_at_zero →
    Cartan.Spec.folded_gate_binding_polar_disk_projection := by
  intro rates chords focal lift punctured closeOrbit moving dim rows force large
  dsimp only
  intro tube caps buffer
  let param := parameter dim
  let sectionMap := roundSection moving rows
  have positive : 0 < param := by
    have lower : (8 : ℝ) ≤ dim := by exact_mod_cast large
    change 0 < (3 : ℝ) / ((dim : ℝ) - 1)
    exact div_pos (by norm_num) (by linarith)
  obtain ⟨polar⟩ := Proof.cartan_folded_binding_polar_meridian moving param positive tube rows caps buffer
  obtain ⟨outer, outerPos, rate⟩ := rates param sectionMap positive polar
  obtain ⟨width, widthPos, small, inside, _, chord⟩ :=
    chords moving param rows positive tube caps buffer polar outer outerPos
  have belowOne : width < 1 := by linarith
  refine ⟨width, widthPos, small, 1 / 2, ?_⟩
  intro state member
  obtain ⟨map, height, solution, jet, image⟩ := member
  obtain ⟨unit, walls⟩ := focal moving param rows positive tube caps buffer polar width widthPos inside height
  have estimate := chord height solution.continuousHeight solution.smoothHeight solution.odd jet.1 (rate height jet)
  obtain ⟨projection, vertical, reads, displacement, scalar, radial⟩ :=
    lift width (1 / 2) (meridian param (roundSection moving rows) height) widthPos unit walls estimate
  have atZero : ‖projection 0‖ ^ 2 + vertical 0 ^ 2 = 0 := by
    simpa using radial 0 (mem_closedBall_self widthPos.le)
  obtain ⟨matrixZero, scalarZero⟩ := sq_add_sq_eq_zero.mp atZero
  refine ⟨projection, vertical, norm_eq_zero.mp matrixZero, scalarZero, displacement, scalar, radial, ?_⟩
  have projectionCont : ContinuousOn projection (closedBall 0 width) := by
    have sumCont := displacement.continuousOn.add (continuousOn_id (s := closedBall 0 width))
    change ContinuousOn (fun key => (projection key - key) + key) (closedBall 0 width) at sumCont
    simpa only [sub_add_cancel] using sumCont
  have raw := punctured moving dim rows positive tube caps buffer height width widthPos belowOne projection vertical reads
  have closed := closeOrbit dim _ width projection vertical widthPos belowOne projectionCont scalar.continuousOn radial raw
  rw [← image, solution.image]
  exact closed

end Cartan.Glue
