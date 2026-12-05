import Cartan.Defs
import Cartan.Lib.FoldedEndpointOrbits
import Cartan.Lib.FoldedSharpContinuation
import Cartan.Lib.FoldedCenterPreparation

namespace Cartan.Spec

/-- For a continuous odd height, the closed graph range equals the closure of the positive open-chamber orbits and their ambient reflections. This closure contains the seam and focal wall samples and all radial accumulation points. -/
def folded_angular_principal_orbit_density : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, (∀ band, ContDiff ℝ Cartan.Round.smoothOrder (rows band)) → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ height : Cartan.Field ℝ, ContinuousOn (Function.uncurry height) (Set.prod Set.univ Cartan.SharpContinuation.labels) → (∀ logq label, label ∈ Cartan.SharpContinuation.labels → height logq (-label) = -height logq label) → Cartan.SharpContinuation.graphRange dim sectionMap height = closure (Cartan.FoldedEndpointOrbits.signedSamples dim (Cartan.Folded.physicalAngularGraph param sectionMap height))

end Cartan.Spec
