import Cartan.Lib.FoldedGateImages
import Cartan.Lib.FoldedCenterPreparation

noncomputable section

open Set Filter Metric Topology
open scoped ContDiff

namespace Cartan.FoldedGateSheetLimits

open FoldedGateImages

abbrev State (dim : ℕ) := unitInterval × Surface dim
abbrev SheetMap (dim : ℕ) := Vec (dim + 4) → Vec (dim + 6)

def binding (dim : ℕ) : Set (Sphere (dim + 5)) :=
  {point | (coordinates dim point.val).snd = 0}

structure Window (dim : ℕ) where
  region : Set (Vec (dim + 6))
  region_open : IsOpen region
  coordinate : Vec (dim + 6) → Vec (dim + 4)
  coordinate_smooth : ContDiff ℝ ∞ coordinate

def Window.Presents {dim : ℕ} (window : Window dim) (surface : Surface dim)
    (chart : SheetMap dim) : Prop :=
  ContDiffOn ℝ ∞ chart (ball 0 2) ∧
  (∀ base ∈ ball 0 2, chart base ∈ Round.inSpace (surface : Set _) ∧
    window.coordinate (chart base) = base) ∧
  Round.inSpace (surface : Set _) ∩ window.region ⊆ chart '' closedBall 0 1

def BoundedSheetsAt {dim : ℕ} (surfaces : ℕ → Surface dim) (point : Sphere (dim + 5)) : Prop :=
  ∃ (window : Window dim) (charts : ℕ → SheetMap dim), point.val ∈ window.region ∧
    (∀ᶠ index in atTop, window.Presents (surfaces index) (charts index)) ∧
    ∀ order : ℕ, ∃ bound : ℝ, ∀ᶠ index in atTop,
      ∀ base ∈ ball 0 2, ‖iteratedFDeriv ℝ order (charts index) base‖ ≤ bound

def BoundedOver {dim : ℕ} (gate : Set (State dim)) (locus : Set (Sphere (dim + 5))) : Prop :=
  ∀ (states : ℕ → State dim) (limit : State dim), (∀ index, states index ∈ gate) →
    Tendsto states atTop (𝓝 limit) → ∀ point ∈ (limit.2 : Set _), point ∈ locus →
      BoundedSheetsAt (fun index => (states index).2) point

def SmoothSheetLimit {dim : ℕ} (surfaces : ℕ → Surface dim) (limit : Surface dim) : Prop :=
  Tendsto surfaces atTop (𝓝 limit) ∧ ∀ point ∈ (limit : Set (Sphere (dim + 5))),
    ∃ (window : Window dim) (charts : ℕ → SheetMap dim) (chart : SheetMap dim),
      point.val ∈ window.region ∧ window.Presents limit chart ∧
      (∀ᶠ index in atTop, window.Presents (surfaces index) (charts index)) ∧
      ∀ order : ℕ, TendstoUniformlyOn (fun index => iteratedFDeriv ℝ order (charts index))
        (iteratedFDeriv ℝ order chart) atTop (closedBall 0 (3 / 2 : ℝ))

def NormalOffsets {dim : ℕ} (surfaces : ℕ → Surface dim) (limit : Surface dim) : Prop :=
  let surface := (limit : Set (Sphere (dim + 5)))
  ∃ (normal : Vec (dim + 6) → Vec (dim + 6)) (offset : ℕ → Vec (dim + 6) → ℝ),
    Round.UnitNormal (dim + 4) (Round.inSpace surface) normal ∧
    (∀ index, ContDiff ℝ ∞ (offset index)) ∧
    (∀ᶠ index in atTop, (surfaces index : Set _) = Round.graph surface normal (offset index)) ∧
    ∀ order : ℕ, ∀ epsilon : ℝ, 0 < epsilon → ∀ᶠ index in atTop,
      ∀ point ∈ Round.inSpace surface, ‖iteratedFDeriv ℝ order (offset index) point‖ < epsilon

end Cartan.FoldedGateSheetLimits
