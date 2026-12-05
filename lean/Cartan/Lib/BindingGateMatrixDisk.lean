import Cartan.Lib.FoldedGateSheetLimits
import Cartan.Lib.FoldedBindingScalarReadout
import Cartan.Lib.PhysicalDivergenceJets

noncomputable section

open Set Metric
open scoped ContDiff

namespace Cartan.BindingGateMatrixDisk

def cap {dim : ℕ} (axis : Vec dim) (matrix : Vec 5) (value : ℝ) : Vec (dim + 6) :=
  FoldedBindingScalarReadout.capPoint axis (Round.appendReal matrix value)

structure PolarDisk {dim : ℕ} (surface : FoldedGateImages.Surface dim) (radius : ℝ)
    (bound : NNReal) (projection : Vec 5 → Vec 5) (vertical : Vec 5 → ℝ) : Prop where
  matrix_zero : projection 0 = 0
  scalar_zero : vertical 0 = 0
  perturbation : LipschitzOnWith (1 / 2) (fun key => projection key - key) (closedBall 0 radius)
  scalar_lip : LipschitzOnWith bound vertical (closedBall 0 radius)
  radial : ∀ key ∈ closedBall 0 radius, ‖projection key‖ ^ 2 + vertical key ^ 2 = ‖key‖ ^ 2
  orbit : ∀ matrix value, ‖matrix‖ ^ 2 + value ^ 2 < radius ^ 2 → ∀ axis : Vec dim, ‖axis‖ = 1 →
    (cap axis matrix value ∈ Round.inSpace (surface : Set _) ↔
      ∃ key ∈ closedBall 0 radius, projection key = matrix ∧ vertical key = value)

structure GraphOn {dim : ℕ} (surface : FoldedGateImages.Surface dim) (radius slab : ℝ)
    (height : Vec 5 → ℝ) : Prop where
  center : height 0 = 0
  values : ∀ matrix ∈ ball 0 radius, |height matrix| ≤ slab / 2
  orbit : ∀ matrix ∈ ball 0 radius, ∀ value : ℝ, |value| < slab → ∀ axis : Vec dim, ‖axis‖ = 1 →
    (cap axis matrix value ∈ Round.inSpace (surface : Set _) ↔ value = height matrix)

def volumeWeight (dim : ℕ) (matrix : Vec 5) (value : ℝ) : ℝ :=
  (Real.sqrt (1 - ‖matrix‖ ^ 2 - value ^ 2)) ^ (dim - 2)

def areaDensity (dim : ℕ) (matrix : Vec 5) (value : ℝ) (slope : Vec 5) : ℝ :=
  volumeWeight dim matrix value * Real.sqrt
    (1 + ‖slope‖ ^ 2 - (value - inner ℝ matrix slope) ^ 2)

def flux (dim : ℕ) (jet : DivergenceJets.Jet 5) : Vec 5 :=
  gradient (areaDensity dim jet.1 jet.2.1) jet.2.2

def source {dim : ℕ} (force : Vec (dim + 6) → ℝ) (axis : Vec dim) (scale : ℝ)
    (jet : DivergenceJets.Jet 5) : ℝ :=
  deriv (fun value => areaDensity dim jet.1 value jet.2.2) jet.2.1 +
    scale * volumeWeight dim jet.1 jet.2.1 * force (cap axis jet.1 jet.2.1)

def DiskEquation {dim : ℕ} (force : Vec (dim + 6) → ℝ) (axis : Vec dim) (scale radius : ℝ)
    (height : Vec 5 → ℝ) : Prop :=
  ∀ matrix ∈ ball 0 radius, DivergenceJets.divergence (flux dim) height matrix =
    source force axis scale (DivergenceJets.firstJet height matrix)

end Cartan.BindingGateMatrixDisk
