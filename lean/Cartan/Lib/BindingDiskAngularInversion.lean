import Cartan.Lib.FoldedShortAngularCover
import Cartan.Lib.FoldedBindingMatrix
import Cartan.Lib.FoldedEndpointOrbitClosure

noncomputable section

open Set
open scoped Matrix.Norms.Frobenius

namespace Cartan.BindingDiskAngularInversion

open Folded FoldedBindingCollar SharpContinuation

def diskLocus (dim : ℕ) (scalar : Vec 5 → ℝ) : Set (Sphere (dim + 5)) :=
  {point | let blocks := coordinates dim point.val
           blocks.snd.snd = scalar (frame.symm blocks.snd.fst)}

def AgreeOn (dim : ℕ) (zone : Set ℝ) (first second : Set (Sphere (dim + 5))) : Prop :=
  ∀ point : Sphere (dim + 5), ‖Round.nonaxial dim point.val‖ ∈ zone →
    (point ∈ first ↔ point ∈ second)

structure DiskBounds (width bound : ℝ) (scalar : Vec 5 → ℝ) : Prop where
  smooth : ContDiffOn ℝ Round.smoothOrder scalar (Metric.ball 0 width)
  origin : scalar 0 = 0
  flat : fderiv ℝ scalar 0 = 0
  hessian : ∀ matrix ∈ Metric.ball 0 width, ‖iteratedFDeriv ℝ 2 scalar matrix‖ ≤ bound
  rotated : ∀ rotation (matrix : Vec 5), matrix ∈ Metric.ball 0 width →
    scalar (FoldedBindingMatrix.action rotation matrix) = scalar matrix
  odd : ∀ matrix ∈ Metric.ball 0 width, scalar (-matrix) = -scalar matrix

abbrev Equation := (ℝ × ℝ) × ℝ → ℝ

def dividedEquation (param : ℝ) (sectionMap : Field (Vec 4)) (scalar : Vec 5 → ℝ) : Equation :=
  fun (site, amp) =>
    let radial := radiusAt param site.1
    let ray := parallelSlice (sectionSlice sectionMap) site.1 site.2 amp
    ray 2 - scalar (radial • FoldedBindingMatrix.diagonal (ray 0) (ray 1)) / radial

def sites (param width : ℝ) (angles : Set ℝ) : Set (ℝ × ℝ) :=
  (radiusAt param ⁻¹' Iio width) ×ˢ angles

def heightWindow : Set ℝ := Icc (-(1 / 2 ^ 23 : ℝ)) (1 / 2 ^ 23)

structure EquationBounds (param : ℝ) (sectionMap : Field (Vec 4)) (width : ℝ)
    (equation : Equation) : Prop where
  continuous : ContinuousOn equation (sites param width labels ×ˢ heightWindow)
  smooth : ∀ site ∈ sites param width (Ioo (0 : ℝ) (Real.pi / 6)), ∀ amp ∈ heightWindow,
    ContDiffAt ℝ Round.smoothOrder equation (site, amp)
  bracket : ∀ site ∈ sites param width labels,
    equation (site, -(1 / 2 ^ 23)) < 0 ∧ 0 < equation (site, 1 / 2 ^ 23)
  transverse : ∀ site ∈ sites param width labels, ∀ amp ∈ heightWindow, ∃ rate : ℝ,
    HasDerivAt (fun value => equation (site, value)) rate amp ∧ 1 / 2 ≤ rate
  reflected : ∀ site ∈ sites param width labels, ∀ amp ∈ heightWindow,
    equation ((site.1, -site.2), -amp) = -equation (site, amp)
  slope : ∀ site ∈ sites param width (Ioo (0 : ℝ) (Real.pi / 6)), ∀ amp ∈ heightWindow,
    √(slopeSq param sectionMap (fun logq label => equation ((logq, label), amp)) site.1 site.2) ≤
      1 / 240000

structure CollarRoot (param : ℝ) (sectionMap : Field (Vec 4)) (width : ℝ)
    (equation : Equation) (angle : Field ℝ) : Prop where
  solves : ∀ site ∈ sites param width labels, equation (site, Function.uncurry angle site) = 0
  continuousHeight : ContinuousOn (Function.uncurry angle) (sites param width labels)
  smoothHeight : ContDiffOn ℝ Round.smoothOrder (Function.uncurry angle)
    (sites param width (Ioo (0 : ℝ) (Real.pi / 6)))
  odd : ∀ logq label, radiusAt param logq < width → label ∈ labels →
    angle logq (-label) = -angle logq label
  size : ∀ logq label, radiusAt param logq < width → label ∈ labels → |angle logq label| ≤ 1 / 2 ^ 23
  slope : ∀ logq label, radiusAt param logq < width → label ∈ Ioo (0 : ℝ) (Real.pi / 6) →
    √(slopeSq param sectionMap angle logq label) ≤ 1 / 120000

end Cartan.BindingDiskAngularInversion
