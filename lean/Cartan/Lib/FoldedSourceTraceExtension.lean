import Cartan.Lib.FoldedBindingSourceLoad
import Cartan.Lib.FoldedMeridianWall
import Cartan.Lib.SquareRoundSpatialModel

noncomputable section

namespace Cartan.FoldedSourceTraceExtension

open Folded FoldedRowBanachParameter FoldedMeridianWall SharpContinuation

abbrev physicalFamily (moving : MovingData) (dim : ℕ) (change : Parameter) : Field (Vec 4) :=
  dilatedSection (parameter dim) (roundSection moving (model (fittedRows moving (parameter dim)) change))

def columns (points : Field (Vec 4)) (beta label : ℝ) : Fin 3 → Vec 4 :=
  ![points beta label, derivAxis 0 points beta label, derivAxis 1 points beta label]

def WallZeros (points : Field (Vec 4)) (beta : ℝ) : Prop :=
  gap (points beta wallAngle).ofLp 2 = 0 ∧ gap (compactNormal points beta wallAngle).ofLp 2 = 0

def dividedGap (points : Field (Vec 4)) (beta label : ℝ) (index : Fin 3) : ℝ :=
  let value := fun angle => gap (points beta angle).ofLp index
  if index = 2 then
    if label = wallAngle then deriv value wallAngle else value label / (label - wallAngle)
  else value label

def resolvedDensity (dim : ℕ) (points : Field (Vec 4)) (beta label : ℝ) : ℝ :=
  let geometry := physicalGeometry dim points beta label
  let orbit := fun index => -(dividedGap (compactNormal points) beta label index /
    dividedGap points beta label index)
  Real.sqrt (1 - (points beta label 2) ^ 2) *
    ((geometry.metric⁻¹ * geometry.secondForm).trace + (∑ index, orbit index) +
      (dim - 1 : ℕ) * geometry.axialCurv)

theorem resolvedDensity_dilated (dim : ℕ) (sectionMap : Field (Vec 4)) (beta label : ℝ)
    (offWall : label ≠ wallAngle) :
    resolvedDensity dim (dilatedSection (parameter dim) sectionMap) beta label =
      FoldedBindingSourceLoad.density dim sectionMap beta label := by
  let points := dilatedSection (parameter dim) sectionMap
  have ratio (index : Fin 3) :
      dividedGap (compactNormal points) beta label index / dividedGap points beta label index =
        gap (compactNormal points beta label).ofLp index / gap (points beta label).ofLp index := by
    by_cases focal : index = 2
    · simp only [dividedGap, focal, ite_eq_left, ite_eq_right offWall]
      exact div_div_div_cancel_right₀ (sub_ne_zero.mpr offWall) _ _
    · simp only [dividedGap, ite_eq_right focal]
  change _ = Real.sqrt (1 - (points beta label 2) ^ 2) *
    (((physicalGeometry dim points beta label).metric⁻¹ *
      (physicalGeometry dim points beta label).secondForm).trace +
      (∑ index, -(gap (compactNormal points beta label).ofLp index / gap (points beta label).ofLp index)) +
      (dim - 1 : ℕ) * (physicalGeometry dim points beta label).axialCurv)
  change resolvedDensity dim points beta label = _
  simp only [resolvedDensity, ratio]

end Cartan.FoldedSourceTraceExtension
