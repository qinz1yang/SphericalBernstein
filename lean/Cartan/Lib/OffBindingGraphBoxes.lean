import Cartan.Lib.FoldedGateSheetLimits
import Cartan.Lib.PhysicalDivergenceJets

noncomputable section

open Set Metric
open scoped ContDiff

namespace Cartan.OffBindingGraphBoxes

def RadiusLabelBound (top : ℝ) (constant : NNReal) (height : Field ℝ) : Prop :=
  LipschitzOnWith constant (fun site : ℝ × ℝ => height (Real.log site.1) site.2)
    (Ioo (0 : ℝ) top ×ˢ SharpContinuation.labels)

structure SphereBox (dim : ℕ) where
  place : Vec (dim + 4) × ℝ → Vec (dim + 6)
  smooth : ContDiffOn ℝ ∞ place (ball 0 4 ×ˢ Ioo (-2) 2)
  unit : ∀ site ∈ ball 0 4 ×ˢ Ioo (-2) 2, ‖place site‖ = 1
  rank : ∀ site ∈ ball 0 4 ×ˢ Ioo (-2) 2, Function.Injective (fderiv ℝ place site)
  injective : InjOn place (ball 0 4 ×ˢ Ioo (-2) 2)

def SphereBox.sheet {dim : ℕ} (box : SphereBox dim) (height : Vec (dim + 4) → ℝ) :
    FoldedGateSheetLimits.SheetMap dim := fun base => box.place (base, height base)

structure SphereBox.GraphOn {dim : ℕ} (box : SphereBox dim) (surface : FoldedGateImages.Surface dim)
    (height : Vec (dim + 4) → ℝ) (slopeBound : ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ height (ball 0 3)
  value : ∀ base ∈ ball 0 3, |height base| ≤ 1
  slope : ∀ base ∈ ball 0 3, ‖gradient height base‖ ≤ slopeBound
  patch : Round.ParametrizesOn (Round.inSpace (surface : Set _)) (box.sheet height) (ball 0 3)
  graph_iff : ∀ base ∈ ball 0 3, ∀ amplitude ∈ Ioo (-2 : ℝ) 2,
    box.place (base, amplitude) ∈ Round.inSpace (surface : Set _) ↔ amplitude = height base

end Cartan.OffBindingGraphBoxes
