import Cartan.Lib.AngularProductCylinder

noncomputable section

namespace Cartan.AngularCylinder

def LevelGraph.surfaceGrad {size : ℕ} (graph : LevelGraph size) (field : Point size → ℝ)
    (point : Point size) : Point size :=
  levelProjection graph.defining point (grad field point)

def LevelGraph.slopeEnergy {size : ℕ} (graph : LevelGraph size) (scale : ℝ)
    (point : Point size) : ℝ :=
  (graph.slope point ^ 2 + scale ^ 2 * graph.distance point ^ 2) / 2

def normalVariation {size : ℕ} (level : Point size → ℝ) (point direction : Point size) :
    Point size :=
  tangent point (fderiv ℝ (unitNormal level) point direction)

def LevelGraph.driftLaplacian {size : ℕ} (graph : LevelGraph size) (drift : ℝ → ℝ)
    (field : Point size → ℝ) (point : Point size) : ℝ :=
  let entry := fun vec =>
    let projected := levelProjection graph.defining point vec
    pairing (fderiv ℝ (graph.surfaceGrad field) point projected) projected
  entry (1, 0) + (∑ index : Fin size, entry (0, EuclideanSpace.single index 1)) +
    drift point.1 * (graph.surfaceGrad field point).1

def LevelGraph.traceRemainder {size : ℕ} (graph : LevelGraph size)
    (centerTrace quotient prescribed : Point size → ℝ) (point : Point size) : ℝ :=
  let normal := unitNormal graph.defining point
  let parallel := unitNormal graph.distance point
  let tensor := hessian graph.distance point
  0 - (centerTrace point + graph.distance point * quotient point) +
    pairing (grad graph.distance point) normal * prescribed point +
    tensor parallel parallel - tensor normal normal

def LevelGraph.slopeBochnerLower {size : ℕ} (graph : LevelGraph size)
    (centerTrace quotient prescribed : Point size → ℝ) (scale : ℝ) (point : Point size) : ℝ :=
  let direction := graph.surfaceGrad graph.distance point
  let rate := length (normalVariation graph.defining point direction)
  let trace := graph.traceRemainder centerTrace quotient prescribed
  fderiv ℝ trace point direction - |prescribed point| * rate * graph.slope point - rate ^ 2 +
    scale ^ 2 * (graph.distance point * trace point + graph.slope point ^ 2)

end Cartan.AngularCylinder
