import Cartan.Lib.BindingCayleyColumns
import Cartan.Lib.FoldedContactGram
import Cartan.Lib.FoldedSlabDistanceFrame

noncomputable section

open scoped Matrix.Norms.Frobenius InnerProductSpace

namespace Cartan.FoldedSlabCenterJet

def lift (points : Field (Vec 3)) (param logq label time meridian : ℝ) : Coords 6 :=
  let slice := measureSlice points param logq label
  ![timeRate param logq * time, meridian / slice.length - slice.drift * time,
    -slice.speed * time, 0, 0, 0]

def offsetRow (points : Field (Vec 3)) (param logq label : ℝ) : Coords 6 :=
  let slice := measureSlice points param logq label
  ![-(timeRate param logq * slice.speed), slice.drift * slice.speed, 1 + slice.speed ^ 2, 0, 0, 0]

def column (points : Field (Vec 3)) (logq label : ℝ) : Fin 3 → Vec 3 :=
  ![derivAxis 0 points logq label, derivAxis 1 points logq label, sliceNormal points logq label]

def secondColumn (points : Field (Vec 3)) (logq label : ℝ) : Fin 3 → Fin 3 → Vec 3 :=
  let second := fun outer inner => derivAxis outer (derivAxis inner points) logq label
  let normalDeriv := fun axis => derivAxis axis (sliceNormal points) logq label
  ![![second 0 0, second 1 0, normalDeriv 0],
    ![second 1 0, second 1 1, normalDeriv 1],
    ![normalDeriv 0, normalDeriv 1, -(points logq label)]]

def restrictedFirstKind (metric : Coords 6 → SqMat 6) (coord : Coords 6)
    (lower first second : Fin 3) : ℝ :=
  let entry := fun axis row col : Fin 3 =>
    coordinateDeriv metric coord (axis.castAdd 3) (row.castAdd 3) (col.castAdd 3)
  (entry first lower second + entry second lower first - entry lower first second) / 2

def meridianFirstKind (points : Field (Vec 3)) (param logq label : ℝ)
    (lower first second : Fin 3) : ℝ :=
  ⟪column points logq label lower, secondColumn points logq label first second⟫_ℝ +
    if lower = 0 ∧ first = 0 ∧ second = 0 then
      -(deriv (timeRate param) logq) / timeRate param logq ^ 3 else 0

def normalAcceleration (points : Field (Vec 3)) (param logq label time meridian : ℝ) : ℝ :=
  let vec := lift points param logq label time meridian
  let second := secondColumn points logq label
  let slice := measureSlice points param logq label
  slice.speed * deriv (timeRate param) logq * time ^ 2 +
    ⟪slice.normal, vec 0 ^ 2 • second 0 0 + (2 * vec 0 * vec 1) • second 0 1 +
      vec 1 ^ 2 • second 1 1⟫_ℝ

end Cartan.FoldedSlabCenterJet
