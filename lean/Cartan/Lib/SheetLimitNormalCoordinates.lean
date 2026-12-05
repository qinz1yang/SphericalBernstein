import Cartan.Lib.FoldedGateSheetLimits

open Filter
open scoped ContDiff

namespace Cartan.SheetLimitNormalCoordinates

abbrev Point (dim : ℕ) := Vec (dim + 6)

abbrev carrier {dim : ℕ} (surface : FoldedGateImages.Surface dim) : Set (Point dim) :=
  Round.inSpace (surface : Set (Sphere (dim + 5)))

structure Tube {dim : ℕ} (limit : FoldedGateImages.Surface dim)
    (normal : Point dim → Point dim) where
  region : Set (Point dim)
  region_open : IsOpen region
  covers : carrier limit ⊆ region
  foot : Point dim → Point dim
  angle : Point dim → ℝ
  foot_smooth : ContDiffOn ℝ ∞ foot region
  angle_smooth : ContDiffOn ℝ ∞ angle region
  foot_mem : Set.MapsTo foot region (carrier limit)
  foot_eq : Set.EqOn foot id (carrier limit)
  angle_zero : Set.EqOn angle 0 (carrier limit)
  reconstruct : ∀ point ∈ region, ‖point‖ = 1 →
    Round.normalPoint (foot point) (normal (foot point)) (angle point) = point

structure LocalHeights {dim : ℕ} (surfaces : ℕ → FoldedGateImages.Surface dim)
    (limit : FoldedGateImages.Surface dim) (normal : Point dim → Point dim)
    (tube : Tube limit normal) (center : Point dim) where
  region : Set (Point dim)
  region_open : IsOpen region
  center_mem : center ∈ region
  height : ℕ → Point dim → ℝ
  smooth : ∀ᶠ index in Filter.atTop, ContDiffOn ℝ ∞ (height index) region
  fiber : ∀ᶠ index in Filter.atTop, ∀ base ∈ carrier limit ∩ region, ∀ point,
    (point ∈ carrier (surfaces index) ∧ tube.foot point = base) ↔
      point = Round.normalPoint base (normal base) (height index base)
  angle_eq : ∀ᶠ index in Filter.atTop, ∀ base ∈ carrier limit ∩ region, ∀ point,
    point ∈ carrier (surfaces index) → tube.foot point = base → height index base = tube.angle point
  derivatives : ∀ order : ℕ, ∀ epsilon : ℝ, 0 < epsilon → ∀ᶠ index in Filter.atTop,
    ∀ base ∈ carrier limit ∩ region, ‖iteratedFDeriv ℝ order (height index) base‖ < epsilon

end Cartan.SheetLimitNormalCoordinates
