import Cartan.Lib.FoldedDoubledRayAtlas
import Cartan.Lib.OffBindingGraphBoxes
import Cartan.Lib.RoundAxialCoordinates
import Cartan.Lib.SlabOrbitLabelReader

noncomputable section

namespace Cartan.OffBindingRayFeet

abbrev Foot (dim : ℕ) := Vec dim × Sphere 4

def disk (dim : ℕ) (cutoff : ℝ) : Set (Foot dim) := {foot | ‖foot.1‖ ≤ cutoff}

def width : ℝ := 1 / 2 ^ 23

def place {dim : ℕ} (ray : FoldedDoubledRayAtlas.RayMap) (foot : Foot dim)
    (amplitude : ℝ) : Vec (dim + 6) :=
  Round.join foot.1 (Real.sqrt (1 - ‖foot.1‖ ^ 2) •
    ray (Real.artanh ‖foot.1‖, foot.2.val, width * amplitude))

def band (dim : ℕ) (ray : FoldedDoubledRayAtlas.RayMap) : Set (Sphere (dim + 5)) :=
  {point | ∃ (foot : Foot dim) (amplitude : ℝ), ‖foot.1‖ < 1 ∧ |amplitude| ≤ 1 ∧
    place ray foot amplitude = point.val}

structure Profile {dim : ℕ} (height : Field ℝ) (profile : Foot dim → ℝ) : Prop where
  continuous : ContinuousOn profile {foot | ‖foot.1‖ < 1}
  value : ∀ foot, ‖foot.1‖ < 1 → |profile foot| ≤ 1
  regular : ∀ foot, 0 < ‖foot.1‖ → ‖foot.1‖ < 1 →
    let radius := Real.sqrt (SharpContinuation.parameter dim) * ‖foot.1‖ /
      Real.sqrt (1 - ‖foot.1‖ ^ 2)
    profile foot = height (Real.log radius) (SlabOrbitLabelReader.labelOf foot.2.val) / width

end Cartan.OffBindingRayFeet
