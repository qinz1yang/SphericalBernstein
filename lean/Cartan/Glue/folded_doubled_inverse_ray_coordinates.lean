import Cartan.Spec.folded_doubled_inverse_ray_coordinates
import Cartan.Spec.folded_doubled_compact_ray_samples
import Cartan.Spec.folded_doubled_meridian_chord_recovery
import Cartan.Spec.folded_doubled_spectral_fiber_chords
import Cartan.Spec.folded_doubled_smooth_cone_inverse
import Cartan.Spec.folded_doubled_amplitude_gradient
import Cartan.Lib.FoldedDoubledConeReadout

namespace Cartan.Glue

theorem folded_doubled_inverse_ray_coordinates :
    Cartan.Spec.folded_doubled_compact_ray_samples → Cartan.Spec.folded_doubled_meridian_chord_recovery →
    Cartan.Spec.folded_doubled_spectral_fiber_chords → Cartan.Spec.folded_doubled_smooth_cone_inverse →
    Cartan.Spec.folded_doubled_amplitude_gradient → Cartan.Spec.folded_doubled_inverse_ray_coordinates := by
  intro samples meridian spectral inverse gradient moving param positive tube rows cap sectionMap buffer ray forward
  have values := samples moving param positive tube rows cap buffer ray forward
  have chords := spectral param sectionMap ray buffer values (meridian moving param tube rows cap buffer)
  obtain ⟨opened, read, left, smooth⟩ := inverse ray forward.smooth chords
  exact FoldedDoubledConeReadout.coordinates_of_inverse values.unit forward.even opened left smooth
    (gradient moving param tube rows cap buffer ray values)

end Cartan.Glue
