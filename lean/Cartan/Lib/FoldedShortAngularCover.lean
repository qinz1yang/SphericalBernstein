import Cartan.Lib.FoldedGateNormalChart
import Cartan.Lib.FoldedBindingCollar
import Cartan.Lib.RoundAxialCoordinates

noncomputable section

open Set

namespace Cartan.FoldedShortAngularCover

open Folded SharpContinuation

structure Presentation (dim : ℕ) (sectionMap : Field (Vec 4))
    (surface : Set (Sphere (dim + 5))) (height : Field ℝ) : Prop where
  image : graphRange dim sectionMap height = surface
  continuousHeight : ContinuousOn (Function.uncurry height) (univ ×ˢ labels)
  smoothHeight : ChamberSmooth height
  odd : ∀ logq label, label ∈ labels → height logq (-label) = -height logq label
  jet : ClosedJet (parameter dim) sectionMap height

structure SheetOn (dim : ℕ) (sectionMap : Field (Vec 4)) (surface : Set (Sphere (dim + 5)))
    (zone : Set ℝ) (height : Field ℝ) : Prop where
  image : ∀ point : Sphere (dim + 5), ‖Round.nonaxial dim point.val‖ ∈ zone →
    (point ∈ graphRange dim sectionMap height ↔ point ∈ surface)
  continuousHeight : ContinuousOn (Function.uncurry height)
    ((FoldedBindingCollar.radiusAt (parameter dim) ⁻¹' zone) ×ˢ labels)
  smoothHeight : ContDiffOn ℝ Round.smoothOrder (Function.uncurry height)
    ((FoldedBindingCollar.radiusAt (parameter dim) ⁻¹' zone) ×ˢ Ioo (0 : ℝ) (Real.pi / 6))
  odd : ∀ logq label, FoldedBindingCollar.radiusAt (parameter dim) logq ∈ zone →
    label ∈ labels → height logq (-label) = -height logq label
  size : ∀ logq label, FoldedBindingCollar.radiusAt (parameter dim) logq ∈ zone →
    label ∈ labels → |height logq label| ≤ 1 / 2 ^ 23
  slope : ∀ logq label, FoldedBindingCollar.radiusAt (parameter dim) logq ∈ zone →
    label ∈ Ioo (0 : ℝ) (Real.pi / 6) →
    √(slopeSq (parameter dim) sectionMap height logq label) ≤ 1 / 120000

def PositiveRays (dim : ℕ) (sectionMap : Field (Vec 4)) (height : Field ℝ)
    (base : Set (Sphere (dim + 5))) (normal : Vec (dim + 6) → Vec (dim + 6))
    (offset : Vec (dim + 6) → ℝ) : Prop :=
  let graph := physicalAngularGraph (parameter dim) sectionMap height
  ∀ beta label, interior beta label → ∀ axis : Vec dim, ‖axis‖ = 1 →
    ∀ foot ∈ Round.inSpace base,
      Round.normalPoint foot (normal foot) (offset foot) = meridianPoint axis (graph beta label) →
      0 < inner ℝ (meridianPoint axis (compactNormal graph beta label))
        (Round.normalDirection foot (normal foot) (offset foot))

end Cartan.FoldedShortAngularCover
