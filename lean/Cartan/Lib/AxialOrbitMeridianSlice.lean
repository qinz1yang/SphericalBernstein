import Cartan.Lib.AxialTraceCharts
import Cartan.Lib.CylinderLiftCurveJets

noncomputable section

open Filter Topology Set
open scoped ContDiff InnerProductSpace

namespace Cartan.AxialOrbitMeridianSlice

open Round Axial AxialTraceCharts Cylinder

theorem slice_data {fiberDim : ℕ} {scale : ℝ} {source : Patch 5 7}
    {fiber : Patch fiberDim (fiberDim + 1)} {direction : Space (fiberDim + 1)}
    {target : Set (Space ((fiberDim + 1) + 6))} {position : Space ((fiberDim + 1) + 6)}
    (atBase : fiber.chart fiber.base = direction)
    (regular : (productPatch scale source fiber).At target position) :
    let meridian := meridianPatch scale source direction
    ContDiffAt ℝ ∞ meridian.chart meridian.base ∧
      Function.Injective (fderiv ℝ meridian.chart meridian.base) ∧
      ∀ᶠ coord in 𝓝 meridian.base, meridian.chart coord ∈ target := by
  let product := productPatch scale source fiber
  let meridian := meridianPatch scale source direction
  let slice := fun coord : Space 5 => join fiber.base coord
  let insertion := (joinCLM fiberDim 5).comp
    ((0 : Space 5 →L[ℝ] Space fiberDim).prod (ContinuousLinearMap.id ℝ (Space 5)))
  have derivative : HasFDerivAt slice insertion source.base := by
    simpa only [slice, insertion, ← joinCLM_apply, Function.comp_def, id_eq] using (joinCLM fiberDim 5).hasFDerivAt.comp source.base
      ((hasFDerivAt_const fiber.base source.base).prodMk (hasFDerivAt_id source.base))
  have smooth : ContDiff ℝ ∞ slice := by
    simpa only [slice, ← joinCLM_apply, Function.comp_def, id_eq] using (joinCLM fiberDim 5).contDiff.comp
      (contDiff_const (c := fiber.base) |>.prodMk (contDiff_id (E := Space 5)))
  have restrict : product.chart ∘ slice = meridian.chart := by
    funext coord
    change liftPoint scale (source.chart ((split fiberDim 5) (join fiber.base coord)).snd)
      (fiber.chart ((split fiberDim 5) (join fiber.base coord)).fst) = _
    rw [Polar.split_join_blocks]
    exact congrArg (liftPoint scale (source.chart coord)) atBase
  have inclusion (vec : Space 5) : insertion vec = join (0 : Space fiberDim) vec := by
    exact joinCLM_apply _ _
  have injective : Function.Injective insertion := by
    intro left right same
    rw [inclusion, inclusion] at same
    have projected := congrArg (fun coord => ((split fiberDim 5) coord).snd) same
    simp only [Polar.split_join_blocks] at projected
    exact projected
  have prodSmooth : ContDiffAt ℝ ∞ product.chart (slice source.base) := regular.smoothAt
  have merDiff := (prodSmooth.differentiableAt (by simp)).hasFDerivAt.comp source.base derivative
  change ContDiffAt ℝ ∞ meridian.chart source.base ∧ _
  refine ⟨restrict ▸ prodSmooth.comp source.base smooth.contDiffAt, ?_, ?_⟩
  · change Function.Injective (fderiv ℝ meridian.chart source.base)
    rw [← restrict, merDiff.fderiv]
    exact regular.derivative_injective.comp injective
  · change ∀ᶠ coord in 𝓝 source.base, meridian.chart coord ∈ target
    rw [← restrict]
    exact derivative.continuousAt.tendsto.eventually regular.locally_mem

theorem angular_perp {dim : ℕ} (scale : ℝ) (source : Patch 5 7) {direction tangent : Space dim}
    (perp : ⟪tangent, direction⟫_ℝ = 0)
    (smooth : ContDiffAt ℝ ∞ (meridianPatch scale source direction).chart source.base)
    (vec : Space 5) :
    ⟪join tangent (0 : Space 6), fderiv ℝ (meridianPatch scale source direction).chart source.base vec⟫_ℝ = 0 := by
  let test := innerSL ℝ (join tangent (0 : Space 6))
  let meridian := meridianPatch scale source direction
  have identity : test ∘ meridian.chart = fun _ => (0 : ℝ) := by
    funext coord
    change ⟪join tangent (0 : Space 6), liftPoint scale (source.chart coord) direction⟫_ℝ = 0
    simp [liftPoint, real_inner_smul_right, join_inner, perp]
  have derivative := test.hasFDerivAt.comp source.base (smooth.differentiableAt (by simp)).hasFDerivAt
  have result := DFunLike.congr_fun derivative.fderiv vec
  change fderiv ℝ (test ∘ meridian.chart) source.base vec = _ at result
  rw [identity, (hasFDerivAt_const (0 : ℝ) source.base).fderiv] at result
  exact result.symm

theorem straight_jet {dim amb : ℕ} {chart : Space dim → Space amb} {base : Space dim}
    {target : Set (Space amb)} (smooth : ContDiffAt ℝ ∞ chart base)
    (locally : ∀ᶠ coord in 𝓝 base, chart coord ∈ target) (vec : Space dim) :
    SurfaceCurveJet target (chart base) (fderiv ℝ chart base vec)
      (fderiv ℝ (fderiv ℝ chart) base vec vec) := by
  have line := CurveJet.line base vec
  refine ⟨chart ∘ (fun step : ℝ => base + step • vec), ?_, ?_⟩
  · simpa only [map_zero, add_zero] using line.comp smooth
  · have tends : Tendsto (fun step : ℝ => base + step • vec) (𝓝 0) (𝓝 base) := by
      simpa using line.velocity.continuousAt.tendsto
    exact tends.eventually locally

end Cartan.AxialOrbitMeridianSlice
