import Cartan.Lib.FoldedShortAngularCover
import Cartan.Lib.FoldedEndpointOrbits

noncomputable section

namespace Cartan.FoldedMeridianRayIncidence

abbrev SiteWithFoot (dim : ℕ) := (ℝ × ℝ) × Vec dim × Vec (dim + 6)

def incidence {dim : ℕ} (meridian : Field (Vec 4)) (base : Set (Sphere (dim + 5)))
    (normal : Vec (dim + 6) → Vec (dim + 6)) (offset : Vec (dim + 6) → ℝ) :
    Set (SiteWithFoot dim) :=
  {site | interior site.1.1 site.1.2 ∧ ‖site.2.1‖ = 1 ∧ site.2.2 ∈ Round.inSpace base ∧
    Round.normalPoint site.2.2 (normal site.2.2) (offset site.2.2) =
      Folded.meridianPoint site.2.1 (meridian site.1.1 site.1.2)}

def pairing {dim : ℕ} (meridian : Field (Vec 4))
    (normal : Vec (dim + 6) → Vec (dim + 6)) (offset : Vec (dim + 6) → ℝ)
    (site : SiteWithFoot dim) : ℝ :=
  inner ℝ (Folded.meridianPoint site.2.1 (compactNormal meridian site.1.1 site.1.2))
    (Round.normalDirection site.2.2 (normal site.2.2) (offset site.2.2))

end Cartan.FoldedMeridianRayIncidence
