import Cartan.Lib.FoldedEndpointOrbits
import Cartan.Lib.FoldedGraphDiagonal
import Cartan.Lib.PatchHausdorffGramDensity
import Cartan.Lib.PhysicalChamberForms

noncomputable section

open MeasureTheory Set
open scoped Matrix.Norms.Frobenius

namespace Cartan.MeridianAngularCube

def openCube (dim : ℕ) : Set (Vec dim) := {coord | ∀ index, coord index ∈ Ioo (0 : ℝ) 1}

def closedCube (dim : ℕ) : Set (Vec dim) := {coord | ∀ index, coord index ∈ Icc (0 : ℝ) 1}

structure AxisChart (dim : ℕ) where
  axis : Vec dim → Vec (dim + 1)
  smooth : ContDiff ℝ 1 axis
  unit : ∀ coord, ‖axis coord‖ = 1
  covers : ∀ direction : Vec (dim + 1), ‖direction‖ = 1 → ∃ coord ∈ closedCube dim, axis coord = direction
  injOn : InjOn axis (openCube dim)
  rank : ∀ coord ∈ openCube dim, Function.Injective (fderiv ℝ axis coord)

def flagPoint (rotation : FoldedGraphDiagonal.Rotation) : traceFree :=
  conjugate rotation (FoldedGraphDiagonal.plane 1 0)

structure FlagChart where
  rotation : Vec 3 → FoldedGraphDiagonal.Rotation
  smooth : ContDiff ℝ 1 (fun coord => (rotation coord).val)
  covers : ∀ target : FoldedGraphDiagonal.Rotation,
    ∃ coord ∈ closedCube 3, flagPoint (rotation coord) = flagPoint target
  injOn : InjOn (flagPoint ∘ rotation) (openCube 3)
  rank : ∀ coord ∈ openCube 3, Function.Injective (fderiv ℝ (flagPoint ∘ rotation) coord)

def angular (dim : ℕ) (param : Vec (dim + 5)) : Vec (dim + 3) := (split (dim + 3) 2 param).fst

def site (dim : ℕ) (param : Vec (dim + 5)) : ℝ × ℝ :=
  let pair := (split (dim + 3) 2 param).snd
  (pair 0, pair 1)

def domain (dim : ℕ) (box : Set (Vec (dim + 3))) : Set (Vec (dim + 5)) :=
  {param | angular dim param ∈ box ∧ site dim param ∈ PhysicalChamberForms.chamber}

abbrev openDomain (dim : ℕ) := domain dim (openCube (dim + 3))

abbrev closedDomain (dim : ℕ) := domain dim (closedCube (dim + 3))

def sample {dim : ℕ} (axis : AxisChart dim) (flag : FlagChart) (point : Vec 4)
    (angles : Vec (dim + 3)) : Vec ((dim + 1) + 6) :=
  let parts := split dim 3 angles
  act (flag.rotation parts.snd) 1 (Folded.meridianPoint (axis.axis parts.fst) point)

def chart {dim : ℕ} (axis : AxisChart dim) (flag : FlagChart) (sectionMap : Field (Vec 4))
    (param : Vec (dim + 5)) : Vec ((dim + 1) + 6) :=
  let base := site dim param
  sample axis flag (sectionMap base.1 base.2) (angular dim param)

def referenceWeight {dim : ℕ} (axis : AxisChart dim) (flag : FlagChart) (angles : Vec (dim + 3)) : ℝ :=
  (fderiv ℝ (sample axis flag !₂[1, 0, 1, 0]) angles).normDet

def factor (dim : ℕ) (weight : Vec (dim + 3) → ℝ) : ℝ :=
  (PatchHausdorffArea.normalization (dim + 5) : ℝ) * ∫ angles in openCube (dim + 3), weight angles

end Cartan.MeridianAngularCube
