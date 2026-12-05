import Cartan.Lib.SignedRadialStrips

noncomputable section

open MeasureTheory

namespace Cartan.AngularCylinder

def chamberSliceEnergy (profile : ℝ × ℝ → ℝ) (time : ℝ) : ℝ :=
  ∫ angle in angularChamber,
    (fderiv ℝ profile (time, angle) (0, 1)) ^ 2 * (3 * Real.cos (3 * angle))

def stripQuadraticTest {size : ℕ} (distance : Point size → ℝ)
    (center sign scale : ℝ) (point : Point size) : ℝ :=
  sign * distance point + scale * (point.1 - center) ^ 2

def levelDriftOperator {size : ℕ} (drift : ℝ → ℝ) (level field : Point size → ℝ)
    (point : Point size) : ℝ :=
  let entry := fun vec => hessian field point (levelProjection level point vec)
    (levelProjection level point vec)
  (entry (1, 0) + ∑ index : Fin size, entry (0, EuclideanSpace.single index 1)) +
    weightedMean drift level point * pairing (grad field point) (unitNormal level point) +
    drift point.1 * (grad field point).1

end Cartan.AngularCylinder
