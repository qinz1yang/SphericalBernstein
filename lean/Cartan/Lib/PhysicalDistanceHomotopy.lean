import Cartan.Lib.CartanOrbitSection
import Cartan.Lib.PhysicalChamberForms
import Cartan.Lib.PhysicalSignedTube

noncomputable section

open Set
open scoped ContDiff

namespace Cartan.PhysicalDistanceHomotopy

variable (dim : ℕ) (center : PhysicalCenter)

abbrev Height (dim : ℕ) := Vec (dim + 6) → ℝ

structure SignedC2 (height : Height dim) : Prop where
  regular : ContDiff ℝ 2 height
  rotated : ∀ rotation orthogonal point, point ∈ Round.inSpace (PhysicalSignedTube.surface dim center) →
    height (act rotation orthogonal point) = height point
  reflected : ∀ point ∈ Round.inSpace (PhysicalSignedTube.surface dim center),
    height (reflection dim point) = -height point

def sectionHeight (height : Height dim) : Field ℝ := fun beta label =>
  height (Polar.sectionPoint dim (physicalPoint center beta label))

def displacedSection (height : Height dim) : Field (Vec 4) := fun beta label =>
  Round.normalPoint (physicalPoint center beta label) (compactNormal (physicalPoint center) beta label)
    (sectionHeight dim center height beta label)

def graphArea (height : Height dim) : ℝ :=
  PhysicalChamberForms.calibration dim * chamberIntegral (fun beta label =>
    (physicalGeometry dim (displacedSection dim center height) beta label).density)

def firstArea (height test : Height dim) : ℝ :=
  deriv (fun step : ℝ => graphArea dim center (height + step • test)) 0

def Solves (time : ℝ) (height : Height dim) : Prop :=
  SignedC2 dim center height ∧ ∀ test, SignedC2 dim center test →
    HasDerivAt (fun step : ℝ => graphArea dim center (height + step • test))
      ((1 - time) * firstArea dim center 0 test) 0

def TrivialKernel (height : Height dim) : Prop :=
  ∀ direction, SignedC2 dim center direction → (∀ test, SignedC2 dim center test →
    HasDerivAt (fun step : ℝ => firstArea dim center (height + step • direction) test) 0 0) →
    ∀ point ∈ Round.inSpace (PhysicalSignedTube.surface dim center), direction point = 0

def distanceSquare (height : Height dim) (beta label : ℝ) : ℝ :=
  let scalar := sectionHeight dim center height
  let metric := (physicalGeometry dim (displacedSection dim center height) beta label).metric
  quadratic metric⁻¹ (fun axis => derivAxis axis scalar beta label) + (160 * scalar beta label) ^ 2

def Gate (height : Height dim) (radius : ℝ) : Prop :=
  (∀ point ∈ Round.inSpace (PhysicalSignedTube.surface dim center), 160 * |height point| ≤ radius) ∧
    ∀ beta label, interior beta label → distanceSquare dim center height beta label ≤ radius ^ 2

def distanceMass (height : Height dim) : ℝ :=
  PhysicalChamberForms.calibration dim * chamberIntegral (fun beta label =>
    (physicalGeometry dim (displacedSection dim center height) beta label).density *
      distanceSquare dim center height beta label)

def parameters : Set (Icc (0 : ℝ) 1) :=
  {time | ∃ height, Solves dim center (time : ℝ) height ∧ Gate dim center height (1 / 2000)}

end Cartan.PhysicalDistanceHomotopy
