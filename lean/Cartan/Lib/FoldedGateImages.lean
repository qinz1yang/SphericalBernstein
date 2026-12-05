import Cartan.Lib.FoldedSharpContinuation

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Cartan.FoldedGateImages

open Folded SharpContinuation

abbrev Surface (dim : ℕ) := TopologicalSpace.Compacts (Sphere (dim + 5))

def imageGate (dim : ℕ) (sectionMap : Field (Vec 4)) (force : Vec (dim + 6) → ℝ) :
    Set (unitInterval × Surface dim) :=
  {point | ∃ map height, Solution dim sectionMap force point.1 map height ∧
    ClosedJet (parameter dim) sectionMap height ∧ range map = (point.2 : Set _)}

def SmoothUpgrade (dim : ℕ) (gate : Set (unitInterval × Surface dim)) : Prop :=
  ∀ (sequence : ℕ → gate) (limit : gate), Tendsto sequence atTop (𝓝 limit) →
    let surface := (limit.val.2 : Set (Sphere (dim + 5)))
    ∃ (subseq : ℕ → ℕ) (normal : Vec (dim + 6) → Vec (dim + 6))
        (offset : ℕ → Vec (dim + 6) → ℝ),
      StrictMono subseq ∧ Round.UnitNormal (dim + 4) (Round.inSpace surface) normal ∧
      (∀ index, ContDiff ℝ ∞ (offset index)) ∧
      (∀ᶠ index in atTop, ((sequence (subseq index)).val.2 : Set _) =
        Round.graph surface normal (offset index)) ∧
      ∀ order : ℕ, ∀ epsilon : ℝ, 0 < epsilon → ∀ᶠ index in atTop,
        ∀ point ∈ Round.inSpace surface, ‖iteratedFDeriv ℝ order (offset index) point‖ < epsilon

def KernelOnGate (dim : ℕ) (sectionMap : Field (Vec 4)) (force : Vec (dim + 6) → ℝ) : Prop :=
  ∀ (time : unitInterval) map height, Solution dim sectionMap force time map height →
    ClosedJet (parameter dim) sectionMap height → ∀ speed : Field ℝ, ChamberSmooth speed →
    ContinuousOn (Function.uncurry speed) (univ ×ˢ labels) →
    (∀ logq label, label ∈ labels → speed logq (-label) = -speed logq label) →
    (∃ bound : ℝ, JetBound (parameter dim) sectionMap speed bound bound) →
    (∀ beta label, Cartan.interior beta label → ∀ axis : Vec dim, ‖axis‖ = 1 →
      HasDerivAt (fun amp : ℝ =>
        let graph := physicalAngularGraph (parameter dim) sectionMap (height + amp • speed)
        (physicalGeometry dim graph beta label).trace -
          (1 - (time : ℝ)) * force (meridianPoint axis (graph beta label))) 0 0) →
    ∀ logq label, label ∈ labels → speed logq label = 0

end Cartan.FoldedGateImages
