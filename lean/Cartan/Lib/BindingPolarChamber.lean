import Cartan.Lib.BindingGateMatrixDisk
import Cartan.Lib.FoldedBindingSignedSource
import Cartan.Lib.FoldedDoubledRayAtlas
import Cartan.Lib.FoldedEndpointOrbitClosure

noncomputable section

open Set Metric

namespace Cartan.BindingPolarChamber

def logAtRadius (param radial : ℝ) : ℝ :=
  Real.log (param * (1 - radial ^ 2) / radial ^ 2) / 2

def meridian (param : ℝ) (sectionMap : Field (Vec 4)) (height : Field ℝ) : Field (Vec 3) :=
  fun radial label =>
    let logq := logAtRadius param radial
    radial • parallelSlice (Folded.sectionSlice sectionMap) logq label (height logq label)

def LogLabelBound (param width bound : ℝ) (height : Field ℝ) : Prop :=
  ∀ logq label, FoldedBindingCollar.radiusAt param logq < width → label ∈ Ioo 0 (Real.pi / 6) →
    |derivAxis 0 height logq label| + |derivAxis 1 height logq label| ≤ bound

def DisplacementChords (width : ℝ) (bound : NNReal) (profile : Field (Vec 3)) : Prop :=
  let source := fun (radial label : ℝ) => radial • FoldedBindingSignedSource.equator label
  ∀ radial ∈ Icc 0 width, ∀ label ∈ SharpContinuation.labels,
    ∀ other ∈ Icc 0 width, ∀ angle ∈ SharpContinuation.labels,
      dist (profile radial label - source radial label) (profile other angle - source other angle) ≤
        (bound : ℝ) * dist (source radial label) (source other angle)

def FocalWalls (width : ℝ) (profile : Field (Vec 3)) : Prop :=
  ∀ radial ∈ Icc 0 width, sliceGap (profile radial (Real.pi / 6)) 2 = 0 ∧
    sliceGap (profile radial (-(Real.pi / 6))) 1 = 0

def ReadsMeridian (width : ℝ) (profile : Field (Vec 3))
    (projection : Vec 5 → Vec 5) (vertical : Vec 5 → ℝ) : Prop :=
  ∀ radial ∈ Icc 0 width, ∀ label ∈ SharpContinuation.labels, ∀ rotation : FoldedBindingDisk.Rotation,
    let key := radial • FoldedDoubledRayAtlas.sourceDirection rotation label
    let sample := profile radial label
    projection key = FoldedBindingDisk.rotatedMatrix rotation (sample 0) (sample 1) ∧
      vertical key = sample 2

def OrbitOn {dim : ℕ} (surface : Set (Sphere (dim + 5))) (squares : Set ℝ) (width : ℝ)
    (projection : Vec 5 → Vec 5) (vertical : Vec 5 → ℝ) : Prop :=
  ∀ matrix value, ‖matrix‖ ^ 2 + value ^ 2 ∈ squares → ∀ axis : Vec dim, ‖axis‖ = 1 →
    (BindingGateMatrixDisk.cap axis matrix value ∈ Round.inSpace surface ↔
      ∃ key ∈ closedBall 0 width, projection key = matrix ∧ vertical key = value)

end Cartan.BindingPolarChamber
