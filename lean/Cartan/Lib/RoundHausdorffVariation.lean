import Cartan.Lib.RoundNormalTube
import Cartan.Lib.ReflectedAxialLift

noncomputable section

open MeasureTheory
open scoped ContDiff InnerProductSpace

namespace Cartan.Round

def patchSphericalMeanVector {dim amb : ℕ} (patch : Patch dim amb) : Space amb :=
  let inverse := (metric patch.chart patch.base)⁻¹
  (dim : ℝ) • patch.chart patch.base + ∑ row : Fin dim, ∑ col : Fin dim,
    let acceleration := second patch.chart patch.base row col
    inverse row col • (acceleration - tangentPart patch.chart patch.base acceleration)

def WeakMeanZero {dim : ℕ} (surface : Set (Cartan.Sphere (dim + 5))) : Prop :=
  ∀ field : Space (dim + 6) → Space (dim + 6), ContDiff ℝ smoothOrder field →
    (∫ point in surface, ⟪field point.val,
      patchSphericalMeanVector (patchAt (dim + 4) (inSpace surface) point.val)⟫_ℝ
      ∂μH[(dim : ℝ) + 4]) = 0

def integratedNormalJacobian {dim : ℕ} (surface : Set (Cartan.Sphere (dim + 5)))
    (normal : Space (dim + 6) → Space (dim + 6)) (speed : Space (dim + 6) → ℝ)
    (time : ℝ) : ℝ :=
  ∫ point in surface,
    (let patch := patchAt (dim + 4) (inSpace surface) point.val
     let moved := graphChart patch.chart (normal ∘ patch.chart) (fun base => time * speed (patch.chart base))
     Cartan.Axial.areaElement moved patch.base / Cartan.Axial.areaElement patch.chart patch.base)
    ∂μH[(dim : ℝ) + 4]

end Cartan.Round
