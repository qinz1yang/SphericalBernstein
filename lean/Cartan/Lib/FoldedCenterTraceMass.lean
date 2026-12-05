import Cartan.Lib.FoldedEnergyTesting
import Cartan.Lib.FoldedSourceForceTrace
import Cartan.Lib.ReflectedAxialLift

noncomputable section

open MeasureTheory Set

namespace Cartan.FoldedCenterTraceMass

def chamberPower (dim : ℕ) (sectionMap : Field (Vec 4)) : ENNReal :=
  let param := SharpContinuation.parameter dim
  let points := Folded.sectionSlice sectionMap
  ∫⁻ logq : ℝ, ∫⁻ label in Ioo (0 : ℝ) (Real.pi / 6),
    let slice := measureSlice points param logq label
    let beta := Folded.sectionBeta sectionMap logq label
    let load := FoldedSourceForceTrace.radiusTrace dim param sectionMap beta label
    ENNReal.ofReal (timeWeight param logq / timeRate param logq * (3 * Real.cos (3 * label)) *
      slice.jac * load ^ 2 / Real.sqrt (1 + slice.speed ^ 2))

def sourcePower (dim : ℕ) (sectionMap : Field (Vec 4)) : ENNReal :=
  let param := SharpContinuation.parameter dim
  positiveIntegral (Real.pi / 2) (Real.pi / 6) fun beta label =>
    let axial := sectionMap beta label 2
    let normal := compactNormal sectionMap beta label
    let area := (physicalGeometry 1 sectionMap beta label).density
    let load := FoldedSourceForceTrace.radiusTrace dim param sectionMap beta label
    24 * Axial.normalLength param (normal 2) * axial ^ 3 * area * load ^ 2

end Cartan.FoldedCenterTraceMass
