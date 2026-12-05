import Cartan.Lib.FoldedSlabRayCoordinates
import Cartan.Lib.SphericalConeCurveFrames

noncomputable section

namespace Cartan.FoldedSlabHeightIncidence

open Set FoldedSlabRayCoordinates
open scoped ContDiff

abbrev labelStrip : Set (ℝ × ℝ) :=
  (Real.exp ⁻¹' Ioo (1 / 4) 13) ×ˢ SharpContinuation.labels

def Representatives (height : Field ℝ) (field : Base → ℝ) : Prop :=
  ∀ site ∈ base, ∃ label ∈ SharpContinuation.labels, ∃ rotation,
    site.2 = ‖site.2‖ • matrixDirection label rotation ∧ field site = height site.1 label

abbrev sphereCone {dim : ℕ} (surface : Set (Sphere (dim + 1))) : Set (Vec (dim + 2)) :=
  SphericalConeCurveFrames.cone (Round.inSpace surface)

def axialPoint {dim : ℕ} (axis : Vec dim) (point : AngularCylinder.Point 6) : Vec (dim + 6) :=
  (split dim 6).symm (WithLp.toLp 2 ((‖point.2‖ * Real.sinh point.1) • axis, point.2))

def Incidence {dim : ℕ} (forward : Source → AngularCylinder.Point 6) (field : Base → ℝ)
    (carrier : Set (Vec (dim + 6))) : Prop :=
  ∀ site ∈ base, let source := (site, field site)
    let point := forward source
    source ∈ domain ∧ 0 < point.1 ∧ point.2 ≠ 0 ∧
      ∀ axis : Vec dim, ‖axis‖ = 1 → axialPoint axis point ∈ carrier

def RegularZeros {space : Type*} [NormedAddCommGroup space] [NormedSpace ℝ space]
    (carrier : Set space) : Prop :=
  ∀ point ∈ carrier, ∃ (region : Set space) (equation : space → ℝ),
    IsOpen region ∧ point ∈ region ∧ ContDiffOn ℝ ∞ equation region ∧
    fderiv ℝ equation point ≠ 0 ∧ ∀ other ∈ carrier ∩ region, equation other = 0

end Cartan.FoldedSlabHeightIncidence
