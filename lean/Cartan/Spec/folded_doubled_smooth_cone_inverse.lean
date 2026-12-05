import Cartan.Defs
import Cartan.Lib.FoldedDoubledRayCone

namespace Cartan.Spec

/-- A smooth ray with the fixed-time inverse chord bounds gives a homogeneous chart with open image and a smooth left inverse there. Its time component is the identity. -/
def folded_doubled_smooth_cone_inverse : Prop :=
  ∀ ray : Cartan.FoldedDoubledRayAtlas.RayMap, ContDiffOn ℝ Cartan.Round.smoothOrder ray {site | site.2.1 ≠ 0} → Cartan.FoldedDoubledRayCone.FiberChords ray → let chart := Cartan.FoldedDoubledRayCone.cone ray; let domain := Cartan.FoldedDoubledRayCone.domain; IsOpen (chart '' domain) ∧ ∃ read : Cartan.AngularCylinder.Point 6 → Cartan.FoldedDoubledRayCone.Source, Set.LeftInvOn read chart domain ∧ ContDiffOn ℝ Cartan.Round.smoothOrder read (chart '' domain)

end Cartan.Spec
