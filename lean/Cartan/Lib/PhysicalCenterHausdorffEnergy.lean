import Cartan.Lib.PhysicalHessianEnergyCore
import Cartan.Lib.EuclidVarDivergence

noncomputable section

open MeasureTheory

namespace Cartan.PhysicalCenterHausdorffEnergy

open PhysicalDistanceHomotopy PhysicalDistanceSchauder PhysicalHessianEnergyCore

def centerIntegral (dim : ℕ) (center : PhysicalCenter) (field : Height dim) : ℝ :=
  ∫ point in centerSet dim center, field point ∂Measure.hausdorffMeasure ((dim : ℝ) + 4)

def testDensity {dim : ℕ} {center : PhysicalCenter} (test : Test dim center)
    (point : Vec (dim + 6)) : ℝ :=
  test.val point ^ 2 + ‖EuclidVar.Analysis.GeometricMeasure.Submanifold.tangentProjectionT
    (centerSet dim center) point (gradient test.val point)‖ ^ 2

end Cartan.PhysicalCenterHausdorffEnergy
