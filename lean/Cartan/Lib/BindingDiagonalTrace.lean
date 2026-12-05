import Cartan.Lib.CartanOrbitSection
import Cartan.Lib.FoldedBindingCollar
import Cartan.Lib.FoldedRadialRowModel

noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace Cartan.BindingDiagonalTrace

def planePart (sample : Vec 4) : Vec 2 := !₂[sample 0, sample 1]

def permute (perm : Equiv.Perm (Fin 3)) (point : Vec 2) : Vec 2 :=
  planePart (Polar.reorder !₂[point 0, point 1, 0, 0] perm 1)

def SignedScalar (radius : ℝ) (field : Vec 2 → ℝ) : Prop :=
  ContDiffOn ℝ ∞ field (Metric.ball 0 radius) ∧ ∀ point : Vec 2, ‖point‖ < radius →
    (∀ perm, field (permute perm point) = field point) ∧ field (-point) = -field point

def sourcePair (beta label : ℝ) : Vec 2 :=
  !₂[Real.sin beta * Real.cos label, Real.sin beta * Real.sin label]

def RepresentsOnCap {target : Type*} (polar : Field target) (cartesian : Vec 2 → target) : Prop :=
  ∃ cap > (0 : ℝ), ∀ beta ∈ Ioo 0 cap, ∀ label ∈ Ioo (0 : ℝ) (Real.pi / 6),
    polar beta label = cartesian (sourcePair beta label)

def rowAngle (data : MovingData) (rows : Folded.BandRows) : Field ℝ := fun beta label =>
  FoldedRadialRowModel.angle data (FoldedRadialRowModel.rowState rows (Real.sin beta ^ 2) label)

structure DiskParam (physical : Field (Vec 4)) (scale : ℝ) (chart : Vec 2 → Vec 4) : Prop where
  center : chart 0 = !₂[0, 0, 1, 0]
  differential : fderiv ℝ (planePart ∘ chart) 0 = scale • ContinuousLinearMap.id ℝ (Vec 2)
  disk : ∃ radius > (0 : ℝ), ContDiffOn ℝ ∞ chart (Metric.ball 0 radius) ∧
    ∀ point : Vec 2, ‖point‖ < radius → ‖chart point‖ = 1 ∧
      (∀ perm, chart (permute perm point) = Polar.reorder (chart point) perm 1) ∧
      chart (-point) = !₂[-(chart point) 0, -(chart point) 1, (chart point) 2, -(chart point) 3]
  samples : RepresentsOnCap physical chart

def graphPoint (height : Vec 2 → ℝ) (point : Vec 2) : Vec 4 :=
  !₂[point 0, point 1, √(1 - ‖point‖ ^ 2 - (height point) ^ 2), height point]

def regularPair (point : Vec 2) : Prop := ∀ index : Fin 3,
  gap (![point 0, point 1, 0, 0] : Fin 4 → ℝ) index ≠ 0

def graphTrace (dim : ℕ) (height : Vec 2 → ℝ) (point : Vec 2) : ℝ :=
  (physicalGeometry dim (fun first second => graphPoint height !₂[first, second])
    (point 0) (point 1)).trace

def matrixSample (physical : Field (Vec 4)) (site : Vec 2) : Vec 2 :=
  planePart (physical (site 0) (site 1))

structure GraphSample (physical : Field (Vec 4)) (height : Vec 2 → ℝ) (beta label : ℝ) : Prop where
  change_smooth : ContDiffAt ℝ 2 (matrixSample physical) !₂[beta, label]
  orientation : 0 < LinearMap.det (fderiv ℝ (matrixSample physical) !₂[beta, label]).toLinearMap
  graph_smooth : ContDiffAt ℝ 2 (graphPoint height) (planePart (physical beta label))
  agreement : (fun site : Vec 2 => physical (site 0) (site 1)) =ᶠ[𝓝 (!₂[beta, label] : Vec 2)]
    (graphPoint height ∘ matrixSample physical)

end Cartan.BindingDiagonalTrace
