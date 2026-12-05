import Cartan.Lib.PhysicalDistanceMassForms

noncomputable section

open scoped ContDiff

namespace Cartan.PhysicalFiberCoordinateData

open PhysicalDistanceMassForms

structure RegularSection (dim : ℕ) (center : PhysicalCenter) (beta label : ℝ) : Prop where
  pointSmooth : ContDiffAt ℝ 2 (Function.uncurry (physicalPoint center)) (beta, label)
  normalSmooth : ContDiffAt ℝ 1 (Function.uncurry (compactNormal (physicalPoint center))) (beta, label)
  pointUnit : ‖physicalPoint center beta label‖ = 1
  normalUnit : ‖compactNormal (physicalPoint center) beta label‖ = 1
  metricNonzero : (PhysicalChamberForms.geometry dim center beta label).metric.det ≠ 0
  axialNonzero : physicalPoint center beta label 2 ≠ 0
  gapsNonzero : ∀ index, gap (physicalPoint center beta label).ofLp index ≠ 0

structure MeridianFrame (geom : PhysicalGeometry) where
  basis : SqMat 2
  curvature : Fin 2 → ℝ
  orthonormal : basis.transpose * geom.metric * basis = 1
  diagonalizes : basis.transpose * geom.secondForm * basis = Matrix.diagonal curvature

def MeridianFrame.slope {geom : PhysicalGeometry} (frame : MeridianFrame geom)
    (covector : Coords 2) : Coords 2 :=
  frame.basis.transpose.mulVec covector

def MeridianFrame.fullCurv {geom : PhysicalGeometry} (frame : MeridianFrame geom)
    (dim : ℕ) (index : Fin (dim + 4)) : ℝ :=
  if meridian : index.val < 2 then frame.curvature ⟨index.val, meridian⟩
  else if orbit : index.val < 5 then geom.gapCurv ⟨index.val - 2, by omega⟩
  else geom.axialCurv

def MeridianFrame.liftSlope {geom : PhysicalGeometry} (frame : MeridianFrame geom)
    (dim : ℕ) : Coords 2 →ₗ[ℝ] Slope (dim + 4) where
  toFun covector := WithLp.toLp 2 fun index =>
    if meridian : index.val < 2 then frame.slope covector ⟨index.val, meridian⟩ else 0
  map_add' left right := by
    ext index
    by_cases meridian : index.val ≤ 1 <;>
      simp [Nat.lt_succ_iff, meridian, MeridianFrame.slope, Matrix.mulVec_add]
  map_smul' scalar covector := by
    ext index
    simp [MeridianFrame.slope, Matrix.mulVec_smul]

def graphGram (factor covector : Coords 2) : SqMat 2 :=
  Matrix.diagonal (fun index => factor index ^ 2) +
    Matrix.of (fun first second => covector first * covector second)

def slopeSquare (factor covector : Coords 2) : ℝ :=
  (covector 0 / factor 0) ^ 2 + (covector 1 / factor 1) ^ 2

end Cartan.PhysicalFiberCoordinateData
