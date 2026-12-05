import Cartan.Lib.FoldedForcingAndIndex
import Cartan.Lib.FoldedBufferedTube
import Cartan.Lib.FoldedSignedContinuation

noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace Cartan.SharpContinuation

open Folded

def parameter (dim : ℕ) : ℝ := 3 / ((dim : ℝ) - 1)

def labels := Icc (-(Real.pi / 6)) (Real.pi / 6)

abbrev SphereMap (dim : ℕ) := Sphere (dim + 4) → Sphere (dim + 5)

def FineCenters (moving : MovingData) (dim : ℕ)
    (claim : BandRows → (Vec (dim + 6) → ℝ) → Prop) : Prop :=
  ∃ cutoff : ℝ, 0 < cutoff ∧ ∀ rows force, preparedCenter moving dim cutoff rows force → claim rows force

private theorem enlargeTolerance {moving : MovingData} {dim : ℕ} {small large : ℝ} {rows force}
    (positive : 0 < small) (larger : small ≤ large) (ready : preparedCenter moving dim small rows force) :
    preparedCenter moving dim large rows force := by
  obtain ⟨bands, embedding, symmetry, sides, smooth, rotations, reflection, error⟩ := ready
  refine ⟨fun band => ⟨(bands band).1, (bands band).2.1, ?_⟩, embedding, symmetry, sides,
    smooth, rotations, reflection, ?_⟩
  · intro order bound value inside
    exact ((bands band).2.2 order bound value inside).trans_le larger
  · intro axis unit logq label height inside bound
    obtain ⟨center, scalar, gradient⟩ := error axis unit logq label height inside bound
    exact ⟨center, scalar.trans_le larger, gradient.trans_le (by nlinarith [sq_nonneg (large - small)])⟩

theorem FineCenters.and {moving : MovingData} {dim : ℕ} {left right}
    (first : FineCenters moving dim left) (second : FineCenters moving dim right) :
    FineCenters moving dim (fun rows force => left rows force ∧ right rows force) := by
  obtain ⟨firstCut, firstPos, firstAt⟩ := first
  obtain ⟨secondCut, secondPos, secondAt⟩ := second
  have positive := lt_min firstPos secondPos
  exact ⟨min firstCut secondCut, positive, fun rows force ready =>
    ⟨firstAt rows force (enlargeTolerance positive (min_le_left ..) ready),
      secondAt rows force (enlargeTolerance positive (min_le_right ..) ready)⟩⟩

theorem FineCenters.select {moving : MovingData} {dim : ℕ} {claim} (fine : FineCenters moving dim claim)
    (centers : smoothCenters moving dim) {tolerance : ℝ} (positive : 0 < tolerance) :
    ∃ rows force, preparedCenter moving dim tolerance rows force ∧ claim rows force := by
  obtain ⟨cutoff, cutoffPos, property⟩ := fine
  have commonPos := lt_min cutoffPos positive
  obtain ⟨rows, force, ready⟩ := centers _ commonPos
  exact ⟨rows, force, enlargeTolerance commonPos (min_le_right ..) ready,
    property rows force (enlargeTolerance commonPos (min_le_left ..) ready)⟩

def slopeSq (param : ℝ) (sectionMap : Field (Vec 4)) (height : Field ℝ) (logq label : ℝ) : ℝ :=
  let slice := measureSlice (sectionSlice sectionMap) param logq label
  let angular := derivAxis 1 height logq label
  let time := timeRate param logq * derivAxis 0 height logq label - slice.drift * angular
  time ^ 2 / (1 + slice.speed ^ 2) + angular ^ 2 / slice.length ^ 2

def energySq (param : ℝ) (sectionMap : Field (Vec 4)) (height : Field ℝ) : ℝ :=
  ∫ logq : ℝ, ∫ label in (0 : ℝ)..(Real.pi / 6),
    let slice := measureSlice (sectionSlice sectionMap) param logq label
    timeWeight param logq / timeRate param logq * (3 * Real.cos (3 * label)) *
      slice.jac * √(1 + slice.speed ^ 2) * (height logq label ^ 2 + slopeSq param sectionMap height logq label)

def testField (test : chamberTests) : Field ℝ := fun logq label => test.val (logq, label)

def areaHessian (param : ℝ) (sectionMap : Field (Vec 4)) (height : Field ℝ) (test : chamberTests) : ℝ :=
  let direction := testField test
  ∫ logq : ℝ, ∫ label in (0 : ℝ)..(Real.pi / 6), 3 * deriv (deriv (fun amp =>
    contactDensity (sectionSlice sectionMap) param logq label
      (height logq label + amp * direction logq label)
      (derivAxis 0 height logq label + amp * derivAxis 0 direction logq label)
      (derivAxis 1 height logq label + amp * derivAxis 1 direction logq label))) 0

def JetBound (param : ℝ) (sectionMap : Field (Vec 4)) (height : Field ℝ) (size slope : ℝ) : Prop :=
  (∀ logq label, label ∈ labels → |height logq label| ≤ size) ∧
    ∀ logq label, label ∈ Ioo (0 : ℝ) (Real.pi / 6) → √(slopeSq param sectionMap height logq label) ≤ slope

def ClosedJet (param : ℝ) (sectionMap : Field (Vec 4)) (height : Field ℝ) : Prop :=
  JetBound param sectionMap height (1 / 2 ^ 23) (1 / 120000)

def ImprovedJet (param : ℝ) (sectionMap : Field (Vec 4)) (height : Field ℝ) : Prop :=
  JetBound param sectionMap height (19 / 10 ^ 9) (83 / 10 ^ 7)

def ChamberSmooth (height : Field ℝ) : Prop :=
  ContDiffOn ℝ ∞ (Function.uncurry height) (univ ×ˢ Ioo (0 : ℝ) (Real.pi / 6))

structure HessianBounds (param : ℝ) (sectionMap : Field (Vec 4)) : Prop where
  center : Spectral.BracketsIndex 2
    (fun test => areaHessian param sectionMap 0 test - (255 / 65536) * energySq param sectionMap (testField test))
    (fun test => areaHessian param sectionMap 0 test + (255 / 65536) * energySq param sectionMap (testField test))
  change : ∀ height, ChamberSmooth height → ClosedJet param sectionMap height → ∀ scale ∈ Icc (0 : ℝ) 1,
    ∀ test, |areaHessian param sectionMap (fun logq label => scale * height logq label) test -
      areaHessian param sectionMap 0 test| ≤
        scale * (791 / 2 ^ 23 + 351 / 120000) * energySq param sectionMap (testField test)

def SmallVolumeDerivative (dim : ℕ) (sectionMap : Field (Vec 4)) (force : Vec (dim + 6) → ℝ) : Prop :=
  ∀ axis : Vec dim, ‖axis‖ = 1 → ∀ logq label, label ∈ Ioo (0 : ℝ) (Real.pi / 6) →
    ∀ height : ℝ, |height| ≤ 1 / 2 ^ 23 →
      |deriv (fun amp => volumeError (parameter dim) sectionMap force axis ![logq, label, amp, 0, 0, 0]) height| ≤
        √(1 + (measureSlice (sectionSlice sectionMap) (parameter dim) logq label).speed ^ 2) / 65536

def graphRange (dim : ℕ) (sectionMap : Field (Vec 4)) (height : Field ℝ) : Set (Sphere (dim + 5)) :=
  let graph := physicalAngularGraph (parameter dim) sectionMap height
  closure {point | ∃ beta ∈ Ioo (0 : ℝ) (Real.pi / 2), ∃ label ∈ labels,
    point ∈ meridianOrbit dim (graph beta label)}

structure Solution (dim : ℕ) (sectionMap : Field (Vec 4)) (force : Vec (dim + 6) → ℝ)
    (time : ℝ) (map : SphereMap dim) (height : Field ℝ) : Prop where
  embedding : Round.Embedding (dim := dim + 4) map
  image : range map = graphRange dim sectionMap height
  continuousHeight : ContinuousOn (Function.uncurry height) (univ ×ˢ labels)
  smoothHeight : ChamberSmooth height
  odd : ∀ logq label, label ∈ labels → height logq (-label) = -height logq label
  trace : ∀ beta label, interior beta label → ∀ axis : Vec dim, ‖axis‖ = 1 →
    let graph := physicalAngularGraph (parameter dim) sectionMap height
    (physicalGeometry dim graph beta label).trace = (1 - time) * force (meridianPoint axis (graph beta label))

def OnClosedGate (dim : ℕ) (sectionMap : Field (Vec 4)) (force : Vec (dim + 6) → ℝ)
    (claim : Field ℝ → Prop) : Prop :=
  ∀ time ∈ Icc (0 : ℝ) 1, ∀ map height, Solution dim sectionMap force time map height →
    ClosedJet (parameter dim) sectionMap height → claim height

def IsBranch (dim : ℕ) (sectionMap : Field (Vec 4)) (force : Vec (dim + 6) → ℝ)
    (family : ℝ → SphereMap dim) (heights : ℝ → Field ℝ) : Prop :=
  ContinuousOn (Function.uncurry family) (Icc (0 : ℝ) 1 ×ˢ univ) ∧
    range (family 0) = orbitImage dim (dilatedSection (parameter dim) sectionMap) ∧
    (∀ logq label, heights 0 logq label = 0) ∧ ∀ time ∈ Icc (0 : ℝ) 1,
      Solution dim sectionMap force time (family time) (heights time) ∧
        ClosedJet (parameter dim) sectionMap (heights time)

end Cartan.SharpContinuation
