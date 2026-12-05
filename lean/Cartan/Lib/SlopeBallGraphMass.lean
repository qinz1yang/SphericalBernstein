import Cartan.Lib.PhysicalSlopeRayDensity
import Cartan.Lib.SchauderCompactGraphArea

noncomputable section

open Set Metric InnerProductSpace
open scoped ContDiff InnerProductSpace

namespace Cartan.SlopeBallGraphMass

open PhysicalSlopeCharts DivergenceJets

variable {dim amb : ℕ} {param : Vec dim → Vec amb} {normal : Vec amb → Vec amb}

theorem density_eq_atlas {point : Vec dim} (paramDiff : DifferentiableAt ℝ param point)
    (normalDiff : DifferentiableAt ℝ (normal ∘ param) point) (value : ℝ) (slope : Vec dim) :
    density param (normal ∘ param) (point, value, slope) =
      PhysicalSchauderAtlas.density param normal (point, value, slope) := by
  let affine := fun base : Vec dim => value + ⟪slope, base - point⟫_ℝ
  have atPoint : affine point = value := by simp [affine]
  have affineDeriv : HasFDerivAt affine (innerSL ℝ slope) point := by
    have shift := (hasFDerivAt_id (𝕜 := ℝ) point).sub_const point
    exact (((innerSL ℝ slope).hasFDerivAt.comp point shift).const_add value)
  have grad : gradient affine point = slope := (hasGradientAt_iff_hasFDerivAt.mpr affineDeriv).gradient
  have gram := SchauderCompactGraphArea.gram_density paramDiff normalDiff affineDeriv.differentiableAt
  change Axial.areaElement (Round.graphChart param (normal ∘ param) affine) point = _
  simpa only [firstJet, atPoint, grad] using gram

theorem graph_rank {field : Vec dim → Vec amb} (paramReg : ContDiffOn ℝ 4 param (ball 0 4))
    (rayReg : RegularRay param field) {point : Vec dim} (member : point ∈ ball 0 4)
    {graph : Vec dim → ℝ} (graphDiff : DifferentiableAt ℝ graph point) (short : |graph point| < 1 / 1024) :
    Function.Injective (fderiv ℝ (Round.graphChart param field graph) point) := by
  let tangent := (ContinuousLinearMap.id ℝ (Vec dim)).prod (fderiv ℝ graph point)
  have rayDeriv : HasFDerivAt (PhysicalSlopeRayDensity.ray param field)
      (fderiv ℝ (PhysicalSlopeRayDensity.ray param field) (point, graph point)) (point, graph point) :=
    ((PhysicalSlopeRayDensity.ray_regular paramReg rayReg (point := (point, graph point)) member).differentiableAt
      (by decide)).hasFDerivAt
  have graphDeriv : HasFDerivAt (Round.graphChart param field graph)
      ((fderiv ℝ (PhysicalSlopeRayDensity.ray param field) (point, graph point)).comp tangent) point := by
    change HasFDerivAt (PhysicalSlopeRayDensity.ray param field ∘ fun pos => (id pos, graph pos)) _ point
    exact rayDeriv.comp point ((hasFDerivAt_id point).prodMk graphDiff.hasFDerivAt)
  rw [graphDeriv.fderiv]
  exact (rayReg.2 point member _ short).comp (fun _ _ same => congrArg Prod.fst same)

end Cartan.SlopeBallGraphMass
