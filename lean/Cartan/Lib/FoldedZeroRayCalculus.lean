import Cartan.Lib.FoldedSlabTraceCoordinates

noncomputable section

namespace Cartan.FoldedZeroRayCalculus

def angularArea (points : Field (Vec 3)) (logq label : ℝ) : ℝ :=
  ‖derivAxis 1 points logq label‖ * ∏ index : Fin 3, sliceGap (points logq label) index

def traceJet (points : Field (Vec 3)) (param logq label : ℝ) : ℝ :=
  let slices := measureSlice points param
  let slice := slices logq label
  let speed := fun radial angle => (slices radial angle).speed
  (∑ index : Fin 4, slice.curv index) +
    (timeRate param logq * derivAxis 0 speed logq label - slice.drift * derivAxis 1 speed logq label) /
      (1 + slice.speed ^ 2) +
    AngularCylinder.radialDrift param (FoldedCoreSlab.timeAt param logq) * slice.speed

end Cartan.FoldedZeroRayCalculus
