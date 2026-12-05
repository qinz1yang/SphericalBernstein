import Cartan.Lib.EquatorNormalVariation

noncomputable section

open MeasureTheory

namespace Cartan.EquatorChamber

def meridianPoint (dim : ℕ) (beta angle : ℝ) : Vec (dim + 6) :=
  Polar.sectionPoint dim (Round.appendReal (sourceSection beta angle) 0)

def profile (dim : ℕ) (field : Vec (dim + 6) → ℝ) : Field ℝ :=
  fun beta angle => field (meridianPoint dim beta angle)

def areaIntegral (dim : ℕ) (field : Vec (dim + 6) → ℝ) : ℝ :=
  ∫ point in Polar.equator dim, field point.val ∂μH[(dim : ℝ) + 4]

def normalExtension (dim : ℕ) (speed : Vec (dim + 6) → ℝ) (point : Vec (dim + 6)) : ℝ :=
  let last := Fin.last (dim + 5)
  speed (direction (point - point last • Round.axis last))

def energyDensity (dim : ℕ) (speed : Vec (dim + 6) → ℝ) (point : Vec (dim + 6)) : ℝ :=
  ‖fderiv ℝ (normalExtension dim speed) point‖ ^ 2 - ((dim : ℝ) + 4) * speed point ^ 2

def angularWeight (dim : ℕ) (beta : ℝ) : ℝ :=
  Real.sin beta ^ 2 * Real.cos beta ^ (dim - 1)

def weightedProfile (dim : ℕ) (field : Vec (dim + 6) → ℝ) : Field ℝ :=
  fun beta angle => angularWeight dim beta * Real.cos (3 * angle) * Real.sin beta ^ 2 *
    profile dim field beta angle

def physicalDensity (dim : ℕ) (test : Field ℝ) : Field ℝ :=
  fun beta angle => angularWeight dim beta * Real.cos (3 * angle) *
    (Real.sin beta ^ 2 * ((derivAxis 0 test beta angle) ^ 2 - ((dim : ℝ) + 4) * test beta angle ^ 2) +
      (derivAxis 1 test beta angle) ^ 2)

def squareDensity (dim : ℕ) (test : Field ℝ) : Field ℝ :=
  fun beta angle => angularWeight dim beta * Real.cos (3 * angle) *
    ((Real.sin beta * derivAxis 0 test beta angle - Real.cos beta * test beta angle) ^ 2 +
      (derivAxis 1 test beta angle) ^ 2 - 4 * test beta angle ^ 2)

end Cartan.EquatorChamber
