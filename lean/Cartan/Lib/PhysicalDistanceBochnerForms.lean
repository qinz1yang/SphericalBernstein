import Cartan.Lib.PhysicalChordGauge
import Mathlib.Analysis.Calculus.Gradient.Basic

noncomputable section

open Set
open Cartan.EuclidVar.Analysis.GeometricMeasure.Submanifold

namespace Cartan.PhysicalDistanceBochnerForms

open PhysicalChordGauge

variable {amb : ℕ}

def tangentialGradient (surface : Set (Vec amb)) (field : Vec amb → ℝ) (point : Vec amb) :=
  tangentProjectionT surface point (gradient field point)

def gaugeEnergy (surface : Set (Vec amb)) (distance : Vec amb → ℝ) (scale : ℝ) (point : Vec amb) :=
  ‖tangentialGradient surface distance point‖ ^ 2 + (scale * distance point) ^ 2

def gaussRemainder (surface : Set (Vec amb)) (distance : Vec amb → ℝ) (scale : ℝ) (point : Vec amb) :=
  let frame := tangentFrameT surface point
  let second := secondFundamentalFormT surface point
  let slope := tangentialGradient surface distance point
  let hess := fun left right => fderiv ℝ (fderiv ℝ distance) point left right +
    fderiv ℝ distance point (second left right)
  (∑ first, ∑ last, hess (frame first) (frame last) ^ 2) +
    inner ℝ (meanCurvatureT surface point) (second slope slope) -
    (∑ index, ‖second (frame index) slope‖ ^ 2) + scale ^ 2 * ‖slope‖ ^ 2

def LaplaceBounds (surface : Set (Vec amb)) (distance : Vec amb → ℝ) (scale trace drift : ℝ) : Prop :=
  ∀ point ∈ surface,
    let density := gaugeEnergy surface distance scale point + trace ^ 2
    let lap := testLaplacian surface distance point
    |lap| ≤ drift * Real.sqrt density ∧
      2 * |lap| * ‖tangentialGradient surface distance point‖ ≤ drift * density

def shapeCap (dim : ℕ) : ℝ := if dim = 4 then 68 else 37

variable (dim : ℕ) (center : PhysicalCenter) (normal : Vec (dim + 6) → Vec (dim + 6))

def TubeCoordinate (distance : Vec (dim + 6) → ℝ) : Prop :=
  ContDiff ℝ 3 distance ∧ ∀ base ∈ Round.inSpace (PhysicalSignedTube.surface dim center),
    ∀ angle : ℝ, |angle| < 1 / 4096 →
      let point := Round.normalPoint base (normal base) angle
      distance point = angle ∧ gradient distance point = Round.normalDirection base (normal base) angle

def centerTrace (base : Vec (dim + 6)) : ℝ :=
  inner ℝ (meanCurvatureT (Round.inSpace (PhysicalSignedTube.surface dim center)) base) (normal base)

def LeafBounds (distance : Vec (dim + 6) → ℝ) : Prop :=
  ∀ base ∈ Round.inSpace (PhysicalSignedTube.surface dim center),
    |centerTrace dim center normal base| ≤ traceCap dim ∧ ∀ angle : ℝ, |angle| ≤ 1 / 320000 →
      let point := Round.normalPoint base (normal base) angle
      let ray := Round.normalDirection base (normal base) angle
      let leafPart := fun vec : Vec (dim + 6) => vec - inner ℝ ray vec • ray
      |testLaplacian (Metric.sphere 0 1) distance point + centerTrace dim center normal base| ≤
          (((dim + 4 : ℕ) : ℝ) + shapeCap dim ^ 2) * |angle| ∧
        ∀ left right : Vec (dim + 6), inner ℝ point left = 0 → inner ℝ point right = 0 →
          |fderiv ℝ (fderiv ℝ distance) point left right| ≤
            shapeCap dim * ‖leafPart left‖ * ‖leafPart right‖

structure GraphTraceBounds (height : PhysicalDistanceHomotopy.Height dim) : Prop where
  euclidean : CurvatureBound (graphSet dim center normal height) (curvatureCap dim)
  spherical : ∀ point ∈ graphSet dim center normal height,
    ‖meanCurvatureT (graphSet dim center normal height) point + ((dim + 4 : ℕ) : ℝ) • point‖ ≤
      2 * traceCap dim
  rayTrace : ∀ base ∈ Round.inSpace (PhysicalSignedTube.surface dim center),
    let point := Round.normalPoint base (normal base) (height base)
    let ray := Round.normalDirection base (normal base) (height base)
    |inner ℝ (meanCurvatureT (graphSet dim center normal height) point) ray -
      centerTrace dim center normal base| ≤ traceCap dim

end Cartan.PhysicalDistanceBochnerForms
