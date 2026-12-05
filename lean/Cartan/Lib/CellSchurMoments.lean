import Cartan.Defs

noncomputable section

namespace Cartan.CellSchurMoments

def regularCoefficients (field : Field Form) : Prop :=
  let regular (entry : Field ℝ) :=
    ContinuousOn (Function.uncurry entry) {point | unitSquare point.1 point.2} ∧
    ∃ bound : ℝ, ∀ time angle, unitSquare time angle → |entry time angle| ≤ bound
  (∀ row col, regular (fun time angle => (field time angle).principal row col)) ∧
    (∀ axis, regular (fun time angle => (field time angle).linear axis)) ∧
    regular (fun time angle => (field time angle).potential)

def cellGradient (height : Field ℝ) (time angle : ℝ) : Coords 2 :=
  fun axis => derivAxis axis height time angle

def gradientEnergy {mesh : Mesh} (cell : Cell mesh) (field : Field Form) (height : Field ℝ) : ℝ :=
  cell.average fun time angle => quadratic (field time angle).principal (cellGradient height time angle)

def meanModeEnergy {mesh : Mesh} (bounds : LocalBounds) (cell : Cell mesh) (field : Field Form)
    (height : Field ℝ) : ℝ :=
  let mean := cell.average height
  let drift := cell.average fun time angle =>
    dotProduct (field time angle).linear (cellGradient height time angle)
  squareIntegral cell.weight * (bounds.eta * gradientEnergy cell field height + 2 * mean * drift -
    (cell.average (bounds.pot field) + bounds.tau) * mean ^ 2)

def shapeMoments {mesh : Mesh} (cell : Cell mesh) (height : Field ℝ) : Coords 4 := fun face =>
  if cell.present face then cell.average height + cell.average (fun time angle =>
    cell.shape face time angle * derivAxis (faceAxis face) height time angle) else 0

def gatherFaces {mesh : Mesh} (cell : Cell mesh) (coordinates : Coords mesh.faces) : Coords 4 :=
  fun face => ∑ index : Fin mesh.faces,
    if cell.faceId face = some index.val then coordinates index else 0

end Cartan.CellSchurMoments
