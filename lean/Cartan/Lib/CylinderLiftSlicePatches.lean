import Cartan.Lib.LevelCylinderGeometry

noncomputable section

open scoped Topology

namespace Cartan.Round

def Patch.ImmersesAt {dim amb : ℕ} (patch : Patch dim amb) (surface : Set (Space amb))
    (point : Space amb) : Prop :=
  patch.chart patch.base = point ∧ ContDiffAt ℝ smoothOrder patch.chart patch.base ∧
    Function.Injective (fderiv ℝ patch.chart patch.base) ∧
    ∀ᶠ coord in nhds patch.base, patch.chart coord ∈ surface

def Patch.PerpColumns {dim amb : ℕ} (patch : Patch dim amb) (vector : Space amb) : Prop :=
  ∀ index, inner ℝ (first patch.chart patch.base index) vector = 0

structure OrthogonalSlicesAt {leftDim rightDim amb : ℕ} (left : Patch leftDim amb)
    (right : Patch rightDim amb) (surface : Set (Space amb)) (point : Space amb) : Prop where
  leftImmerses : left.ImmersesAt surface point
  rightImmerses : right.ImmersesAt surface point
  orthogonal : ∀ row col,
    inner ℝ (first left.chart left.base row) (first right.chart right.base col) = 0

end Cartan.Round

namespace Cartan.Cylinder

open Cartan.Round

def horizontalLiftSlice {dim : ℕ} (patch : Patch 5 7) (direction : Space dim) : Patch 5 (dim + 6) :=
  ⟨fun coord => location (axial (patch.chart coord)) (horizontal (patch.chart coord)) direction,
    patch.base⟩

def orbitLiftSlice {dim fiberDim : ℕ} (point : Space 7) (fiber : Patch fiberDim dim) :
    Patch fiberDim (dim + 6) :=
  ⟨fun coord => location (axial point) (horizontal point) (fiber.chart coord), fiber.base⟩

def liftConormal {dim : ℕ} (point : Space 7) (direction : Space dim) (vector : Space 7) :
    Space (dim + 6) :=
  join (((Real.cosh (axial point))⁻¹ * axial vector) • direction)
    (horizontal vector - (Real.tanh (axial point) * axial vector) • horizontal point)

end Cartan.Cylinder
