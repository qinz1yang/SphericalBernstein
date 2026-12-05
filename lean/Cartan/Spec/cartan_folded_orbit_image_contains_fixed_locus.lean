import Cartan.Defs
import Cartan.Lib.FoldedSmoothCenters

namespace Cartan.Spec

/-- At positive dilation the binding sample realizes every point of the fixed axial sphere, for arbitrary rows. -/
def cartan_folded_orbit_image_contains_fixed_locus : Prop :=
  ∀ (data : Cartan.MovingData) (rows : Cartan.Folded.BandRows) (dim : ℕ) (param : ℝ), 0 < param → {point : Cartan.Sphere (dim + 5) | Cartan.sigma point = point} ⊆ Cartan.Folded.orbitImage dim (Cartan.Folded.dilatedSection param (Cartan.Folded.roundSection data rows))

end Cartan.Spec
