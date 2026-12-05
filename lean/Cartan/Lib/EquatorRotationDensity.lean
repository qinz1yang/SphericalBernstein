import Cartan.Lib.EquatorNormalVariation

noncomputable section

open MeasureTheory

namespace Cartan.Polar

def equatorRotationDeriv {k : ℕ} (row col : Fin (k + 5))
    (field : Cartan.Vec (k + 6) → ℝ) (point : Cartan.Vec (k + 6)) : ℝ :=
  fderiv ℝ field point (point row.castSucc • Cartan.Round.axis col.castSucc -
    point col.castSucc • Cartan.Round.axis row.castSucc)

def equatorSlopeSq (k : ℕ) (field : Cartan.Vec (k + 6) → ℝ) (point : Cartan.Vec (k + 6)) : ℝ :=
  ∑ row : Fin (k + 5), ∑ col ∈ Finset.Ioi row, (equatorRotationDeriv row col field point) ^ 2

def equatorRotationLaplacian (k : ℕ) (field : Cartan.Vec (k + 6) → ℝ)
    (point : Cartan.Vec (k + 6)) : ℝ :=
  ∑ row : Fin (k + 5), ∑ col ∈ Finset.Ioi row,
    equatorRotationDeriv row col (equatorRotationDeriv row col field) point

def equatorGraphDensity (k : ℕ) (height : Cartan.Vec (k + 6) → ℝ) (point : Cartan.Vec (k + 6)) : ℝ :=
  let cosine := Real.cos (height point)
  cosine ^ (k + 3) * Real.sqrt (cosine ^ 2 + equatorSlopeSq k height point)

def equatorEnergyDensity (k : ℕ) (field : Cartan.Vec (k + 6) → ℝ) (point : Cartan.Vec (k + 6)) : ℝ :=
  equatorSlopeSq k field point - ((k : ℝ) + 4) * field point ^ 2

def equatorIntegral (k : ℕ) (field : Cartan.Vec (k + 6) → ℝ) : ℝ :=
  ∫ point in equator k, field point.val ∂μH[(k : ℝ) + 4]

def equatorPatchJacobi (k : ℕ) (field : Cartan.Vec (k + 6) → ℝ) (point : Cartan.Vec (k + 6)) : ℝ :=
  let patch := Cartan.Round.patchAt (k + 4) (Cartan.Round.inSpace (equator k)) point
  Cartan.Round.jacobi patch.chart patch.base (equatorUnitNormal k point) (field ∘ patch.chart)

end Cartan.Polar
