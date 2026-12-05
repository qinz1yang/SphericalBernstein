import Cartan.Defs
import Cartan.Lib.FoldedCenterPreparation

namespace Cartan.Spec

/-- An embedded folded orbit image is invariant under the full rotation group and its two complementary domains are exchanged by the involution. The fixed axial sphere in the image detects the sign of the normal action. -/
def cartan_folded_orbit_signed_sides : Prop :=
  ∀ (data : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → ∀ rows : Cartan.Folded.BandRows, let param := 3 / ((dim : ℝ) - 1); let surface := Cartan.Folded.orbitImage dim (Cartan.Folded.dilatedSection param (Cartan.Folded.roundSection data rows)); Cartan.FoldedCenterPreparation.SphereImage dim surface → Cartan.invariant surface ∧ Cartan.exchangesSides surface

end Cartan.Spec
