import Cartan.Lib.EmbeddedPatchGerms

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Cartan.BindingChartProjectedPatch

open Round

theorem projected_section {dim amb : ℕ} {surface : Set (Vec amb)}
    {patch : Patch dim amb} {point : Vec amb} (here : patch.At surface point)
    {Target : Type*} [NormedAddCommGroup Target] [NormedSpace ℝ Target]
    [FiniteDimensional ℝ Target] (project : Vec amb →L[ℝ] Target)
    (rank : Function.Bijective (project.comp (fderiv ℝ patch.chart patch.base))) :
    ∃ lift : Target → Vec amb, lift (project point) = point ∧
      (∀ᶠ coord in 𝓝 (project point), ContDiffAt ℝ ∞ lift coord ∧
        lift coord ∈ surface ∧ project (lift coord) = coord) ∧
      ∀ᶠ other in 𝓝 point, other ∈ surface → lift (project other) = other := by
  obtain ⟨rfl, domain, inside, param⟩ := here
  let chart := project ∘ patch.chart
  let linear := project.comp (fderiv ℝ patch.chart patch.base)
  let equiv := (LinearEquiv.ofBijective linear.toLinearMap rank).toContinuousLinearEquiv
  have derivative : HasFDerivAt chart (equiv : _ →L[ℝ] _) patch.base :=
    project.hasFDerivAt.comp _ ((param.2.1.contDiffAt (param.1.mem_nhds inside)).differentiableAt
      (by simp)).hasFDerivAt
  obtain ⟨small, opened, member, subset, _, openImage, inverse, left, smooth⟩ :=
    NormalTube.exists_open_inverse param.1 (project.contDiff.comp_contDiffOn param.2.1) inside equiv derivative
  have targetOpen := openImage small Subset.rfl opened
  let lift := patch.chart ∘ inverse
  refine ⟨lift, congrArg patch.chart (left _ member), ?_, ?_⟩
  · filter_upwards [targetOpen.mem_nhds (mem_image_of_mem chart member)] with coord hits
    obtain ⟨source, ins, rfl⟩ := hits
    have recover := left source ins
    have into := EmbeddedPatchGerms.chart_mapsTo param (subset ins)
    have chartSmooth := param.2.1.contDiffAt (param.1.mem_nhds (subset ins))
    have inverseSmooth := smooth.contDiffAt (targetOpen.mem_nhds (mem_image_of_mem chart ins))
    refine ⟨(recover.symm ▸ chartSmooth).comp _ inverseSmooth, ?_, ?_⟩
    · change patch.chart (inverse (chart source)) ∈ surface
      rw [recover]
      exact into
    · change project (patch.chart (inverse (chart source))) = chart source
      rw [recover]; rfl
  · apply eventually_nhdsWithin_iff.mp
    filter_upwards [EmbeddedPatchGerms.chart_image_mem param inside (opened.mem_nhds member)] with other hits
    obtain ⟨source, ins, rfl⟩ := hits
    exact congrArg patch.chart (left source ins)

end Cartan.BindingChartProjectedPatch
