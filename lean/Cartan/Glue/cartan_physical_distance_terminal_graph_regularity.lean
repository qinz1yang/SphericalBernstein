import Cartan.Spec.cartan_physical_distance_terminal_graph_regularity
import Cartan.Spec.physical_schauder_chart_euler_equation
import Cartan.Spec.physical_short_tube_c2_sphere_parametrization
import Cartan.Spec.physical_chart_euler_radial_mean
import Cartan.Spec.round_stereographic_minimal_graph_smooth
import Cartan.Spec.round_c2_radial_mean_image_regularity
import Cartan.Spec.round_smooth_parametrization_of_regular_c2_range
import Cartan.Lib.RoundRadialMeanMinimality

namespace Cartan.Glue

theorem cartan_physical_distance_terminal_graph_regularity :
    Cartan.Spec.physical_schauder_chart_euler_equation →
    Cartan.Spec.physical_short_tube_c2_sphere_parametrization →
    Cartan.Spec.physical_chart_euler_radial_mean →
    Cartan.Spec.round_stereographic_minimal_graph_smooth →
    Cartan.Spec.round_c2_radial_mean_image_regularity →
    Cartan.Spec.round_smooth_parametrization_of_regular_c2_range →
    Cartan.Spec.cartan_physical_distance_terminal_graph_regularity := by
  intro euler parametrize meanVector scalarSmooth regularImage smoothRange dim center normal rows tube
    bounds height solves gate
  have short : PhysicalSchauderVariation.inTube dim center height := by
    intro point member
    linarith [gate.1 point member]
  obtain ⟨rough, embedded, image⟩ := parametrize dim center normal tube height solves.1.regular short
  have radial := meanVector dim center normal tube height solves.1.regular short (fun patch =>
    euler dim center normal rows tube bounds patch (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1) height solves gate)
  rw [← image] at radial
  have regular := regularImage scalarSmooth (dim + 4) (by omega) rough embedded radial
  obtain ⟨endpoint, smooth, same⟩ := smoothRange (dim + 4) rough embedded regular
  refine ⟨endpoint, smooth, same.trans image, ?_⟩
  rw [same]
  exact RoundRadialMeanMinimality.minimal_of_radial_mean (isCompact_range embedded.isEmbedding.continuous) radial

end Cartan.Glue
