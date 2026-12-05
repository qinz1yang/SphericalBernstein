import Cartan.Spec.cartan_signed_equator_deformation_normal_graph
import Cartan.Spec.cartan_equator_retracted_family_smooth
import Cartan.Spec.cartan_equator_foot_local_inverse
import Cartan.Spec.cartan_equator_foot_bijective_near_zero
import Cartan.Spec.cartan_equator_latitude_graph_of_foot_inverse
import Cartan.Spec.cartan_equator_graph_speed_support_and_sign
import Cartan.Spec.round_height_speed_smooth_along

namespace Cartan.Glue

theorem cartan_signed_equator_deformation_normal_graph :
    Cartan.Spec.cartan_equator_retracted_family_smooth →
    Cartan.Spec.cartan_equator_foot_local_inverse →
    Cartan.Spec.cartan_equator_foot_bijective_near_zero →
    Cartan.Spec.cartan_equator_latitude_graph_of_foot_inverse →
    Cartan.Spec.cartan_equator_graph_speed_support_and_sign →
    Cartan.Spec.round_height_speed_smooth_along →
    Cartan.Spec.cartan_signed_equator_deformation_normal_graph := by
  intro retractSmooth localInverse globalBijection latitude speedSigns speedSmooth dim family deformation
  have regular := retractSmooth dim family deformation.2.1
  have inverses := localInverse dim family deformation.1 regular
  have bijective := globalBijection dim family deformation.1
    (fun point member => (regular point member).continuousAt) inverses
  obtain ⟨_, _, _, radius, positive, onInterval⟩ := deformation.2.2
  have sphereValues : ∀ᶠ time : ℝ in nhds (0 : ℝ),
      ∀ point ∈ Cartan.Round.inSpace (Cartan.Polar.equator dim), ‖family (time, point)‖ = 1 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) positive] with time inside
    exact (onInterval time (by simpa [Metric.mem_ball, Real.dist_eq] using inside)).1
  obtain ⟨height, initial, smooth, principal, graphs⟩ :=
    latitude dim family deformation.1 sphereValues regular inverses bijective
  exact ⟨height, initial, smooth, ⟨speedSmooth _ _ _ height smooth,
    speedSigns dim family height deformation principal graphs⟩, graphs⟩

end Cartan.Glue
