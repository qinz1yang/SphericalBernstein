import Cartan.Defs
import Cartan.Lib.OffBindingRayFeet

namespace Cartan.Spec

/-- The closure of a single angular orbit graph lies in the union of the closed height band and the binding. At each off-binding foot in the open tube a physical ray meets this closure exactly at the supplied continuous profile, including on the axial face. -/
def folded_off_binding_orbit_incidence : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ ray : Cartan.FoldedDoubledRayAtlas.RayMap, Cartan.FoldedDoubledRayAtlas.Forward param sectionMap ray → Cartan.FoldedDoubledRayAtlas.Coordinates ray → ∀ (height : Cartan.Field ℝ) (profile : Cartan.OffBindingRayFeet.Foot dim → ℝ), Cartan.OffBindingRayFeet.Profile height profile → let surface := Cartan.SharpContinuation.graphRange dim sectionMap height; surface ⊆ Cartan.OffBindingRayFeet.band dim ray ∪ Cartan.FoldedGateSheetLimits.binding dim ∧ ∀ foot : Cartan.OffBindingRayFeet.Foot dim, ‖foot.1‖ < 1 → ∀ amplitude ∈ Set.Ioo (-2 : ℝ) 2, Cartan.OffBindingRayFeet.place ray foot amplitude ∈ Cartan.Round.inSpace surface ↔ amplitude = profile foot

end Cartan.Spec
