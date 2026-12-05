import Cartan.Lib.FoldedEndpointOrbits
import Cartan.Lib.PhysicalChamberForms

noncomputable section

open MeasureTheory Set

namespace Cartan.MeridianProfileLocalization

def orbitPatch (dim : ℕ) (meridian : Field (Vec 4)) (sites : Set (ℝ × ℝ)) :
    Set (Sphere (dim + 5)) :=
  {point | ∃ site ∈ sites, point ∈ Folded.meridianOrbit dim (meridian site.1 site.2)}

def RectangleMass (dim : ℕ) (meridian : Field (Vec 4)) (factor : ℝ) : Prop :=
  ∀ betaLo betaHi labelLo labelHi : ℝ, betaLo < betaHi → labelLo < labelHi →
    let rect := Ioo betaLo betaHi ×ˢ Ioo labelLo labelHi
    rect ⊆ PhysicalChamberForms.chamber →
      area (orbitPatch dim meridian rect) = ENNReal.ofReal (factor *
        ∫ site in rect, (physicalGeometry dim meridian site.1 site.2).density)

def halfIntegral (dim : ℕ) (meridian : Field (Vec 4)) (weight : Vec (dim + 6) → ℝ) : ℝ :=
  ∫ point in FoldedEndpointOrbits.positiveSamples dim meridian, weight point.val
    ∂(Measure.hausdorffMeasure ((dim : ℝ) + 4))

end Cartan.MeridianProfileLocalization
