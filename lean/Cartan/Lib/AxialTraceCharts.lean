import Cartan.Lib.ReflectedAxialLift

noncomputable section

namespace Cartan.AxialTraceCharts

open Cartan.Round Cartan.Axial

def meridianPatch {dim : ℕ} (scale : ℝ) (source : Patch 5 7) (direction : Space dim) :
    Patch 5 (dim + 6) :=
  ⟨fun coord => liftPoint scale (source.chart coord) direction, source.base⟩

def productPatch {fiberDim : ℕ} (scale : ℝ) (source : Patch 5 7)
    (fiber : Patch fiberDim (fiberDim + 1)) : Patch (fiberDim + 5) ((fiberDim + 1) + 6) :=
  ⟨fun coord => let pair := Cartan.split fiberDim 5 coord
                liftPoint scale (source.chart pair.snd) (fiber.chart pair.fst),
    join fiber.base source.base⟩

def meridianMetric (scale : ℝ) (source : Patch 5 7) : Square 5 :=
  let length := dilationLength scale (axial (source.chart source.base))
  let heightDeriv index := axial (first source.chart source.base index)
  fun row col => (metric source.chart source.base row col +
    (scale⁻¹ - 1) / length ^ 2 * heightDeriv row * heightDeriv col) / length ^ 2

end Cartan.AxialTraceCharts
