import Cartan.Lib.PhysicalDistanceHomotopy
import Cartan.Lib.PhysicalDistanceJetFields

noncomputable section

namespace Cartan.PhysicalDistanceChamberVariation

abbrev Label := ℝ × ℝ
abbrev Jet (dim : ℕ) := ℝ × (Vec (dim + 6) →L[ℝ] ℝ)

def foot (dim : ℕ) (center : PhysicalCenter) (label : Label) : Vec (dim + 6) :=
  Polar.sectionPoint dim (physicalPoint center label.1 label.2)

def sectionNormal (center : PhysicalCenter) : Field (Vec 4) :=
  compactNormal (physicalPoint center)

def sectionData (center : PhysicalCenter) (label : Label) :
    Vec 4 × Vec 4 × (Fin 2 → Vec 4) × (Fin 2 → Vec 4) :=
  (physicalPoint center label.1 label.2, sectionNormal center label.1 label.2,
    fun axis => derivAxis axis (physicalPoint center) label.1 label.2,
    fun axis => derivAxis axis (sectionNormal center) label.1 label.2)

def meridianVelocity (dim : ℕ) (center : PhysicalCenter) (label : Label)
    (jet : Jet dim) (axis : Fin 2) : Vec 4 :=
  let data := sectionData center label
  Real.cos jet.1 • data.2.2.1 axis + Real.sin jet.1 • data.2.2.2 axis +
    jet.2 (Polar.sectionPoint dim (data.2.2.1 axis)) •
      ((-Real.sin jet.1) • data.1 + Real.cos jet.1 • data.2.1)

def meridianDet (dim : ℕ) (center : PhysicalCenter) (label : Label) (jet : Jet dim) : ℝ :=
  let velocity := meridianVelocity dim center label jet
  (Matrix.of (fun first second : Fin 2 => inner ℝ (velocity first) (velocity second))).det

def fiberDensity (dim : ℕ) (center : PhysicalCenter) (label : Label) (jet : Jet dim) : ℝ :=
  let data := sectionData center label
  let point := Round.normalPoint data.1 data.2.1 jet.1
  √(meridianDet dim center label jet) * (∏ index : Fin 3, gap point.ofLp index) *
    point 2 ^ (dim - 1)

def graphIntegral (dim : ℕ) (center : PhysicalCenter)
    (field : PhysicalDistanceJetFields.JetField (dim + 6)) : ℝ :=
  PhysicalChamberForms.calibration dim * chamberIntegral (fun beta label =>
    fiberDensity dim center (beta, label) (field (foot dim center (beta, label))))

def tubeJets (dim : ℕ) : Set (Label × Jet dim) :=
  {pair | pair.1 ∈ PhysicalChamberForms.chamber ∧ |pair.2.1| < 1 / 1024}

def fiberDerivative (dim : ℕ) (center : PhysicalCenter) (pair : Label × Jet dim) :
    Jet dim →L[ℝ] ℝ :=
  fderiv ℝ (fiberDensity dim center pair.1) pair.2

def clampHeight (height : ℝ) : ℝ := max (-(1 / 320000 : ℝ)) (min (1 / 320000) height)

def variationIntegral (dim : ℕ) (center : PhysicalCenter)
    (test field : PhysicalDistanceJetFields.JetField (dim + 6)) : ℝ :=
  PhysicalChamberForms.calibration dim * chamberIntegral (fun beta label =>
    let point := foot dim center (beta, label)
    let jet := field point
    fiberDerivative dim center ((beta, label), (clampHeight jet.1, jet.2)) (test point))

structure RegularSection (dim : ℕ) (center : PhysicalCenter) : Prop where
  dataContinuous : ContinuousOn (sectionData center) PhysicalChamberForms.chamber
  dataBounded : ∃ bound : ℝ, ∀ label ∈ PhysicalChamberForms.chamber, ‖sectionData center label‖ ≤ bound
  footCompact : ∃ domain : Set (Vec (dim + 6)), IsCompact domain ∧
    ∀ label ∈ PhysicalChamberForms.chamber, foot dim center label ∈ domain

structure ControlledDensity (dim : ℕ) (center : PhysicalCenter) : Prop where
  continuous : ContinuousOn (fun pair : Label × Jet dim => fiberDensity dim center pair.1 pair.2)
    (tubeJets dim)
  differentiable : ∀ pair ∈ tubeJets dim, DifferentiableAt ℝ (fiberDensity dim center pair.1) pair.2
  derivativeContinuous : ContinuousOn (fiberDerivative dim center) (tubeJets dim)
  derivativeBounded : ∀ radius : ℝ, ∃ bound : ℝ, ∀ pair ∈ tubeJets dim,
    ‖pair.2‖ ≤ radius → ‖fiberDerivative dim center pair‖ ≤ bound

end Cartan.PhysicalDistanceChamberVariation
