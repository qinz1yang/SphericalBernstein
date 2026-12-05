import Cartan.Lib.FoldedPhysicalCenterFrame

noncomputable section

open Set Filter Function
open scoped ContDiff Topology InnerProductSpace

namespace Cartan.FoldedPhysicalMeridianRank

open Folded FoldedCenterPreparation FoldedSignedAxialSlice FoldedSignedParallelCoordinates FoldedPhysicalParallelCoordinates
open FoldedRoundSectionRegularity FoldedCompactChartRecovery FoldedPhysicalCenterFrame

def includeCenter : (ℝ × ℝ) →L[ℝ] Parameter := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
  ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0)

private theorem center_injective : Injective includeCenter := by
  intro p q equal
  have front := congrArg (fun x : Parameter => x.1) equal
  have back := congrArg (fun x : Parameter => x.2.1) equal
  exact Prod.ext front back

private theorem center_chart (points : Field (Vec 3)) (point : ℝ × ℝ) :
    chart points (includeCenter point) = (point.1, points point.1 point.2) := by
  change (point.1, parallelSlice points point.1 point.2 0) = _
  simp [parallelSlice]

private theorem composed_rank (tubeMap : Parameter → ℝ × Vec 3) (field : ℝ × ℝ → Vec 4) (param : ℝ) (base : ℝ × ℝ)
    (hp : 0 < param) (bound : (tubeMap (includeCenter base)).1 ^ 2 < 1)
    (smooth : ContDiffAt ℝ ∞ tubeMap (includeCenter base)) (inj : Injective (fderiv ℝ tubeMap (includeCenter base)))
    (agree : field =ᶠ[𝓝 base] pack param ∘ tubeMap ∘ includeCenter) : Injective (fderiv ℝ field base) := by
  have ic := includeCenter.hasFDerivAt (x := base)
  have dc := (smooth.differentiableAt (by simp)).hasFDerivAt
  have dp := (pack_smooth hp bound).differentiableAt (by simp)
  rw [agree.fderiv_eq, (dp.hasFDerivAt.comp base (dc.comp base ic)).fderiv]
  exact (pack_injective_deriv hp bound).comp (inj.comp center_injective)

theorem signedFoot_rank {data : MovingData} {param : ℝ} (hp : 0 < param) (tube : BufferedTube data param)
    (rows : BandRows) (cap : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows))
    {axis label : ℝ} (bound : axis ^ 2 < 1) (inLabel : label ∈ FoldedSquareTube.labels) :
    Injective (fderiv ℝ (uncurry (physicalFoot param data rows)) (axis, label)) := by
  let base := (axis, label)
  let points := signedAngular data rows
  let tubeMap := chart points
  have ⟨cs, ci⟩ := signed_chart_regular tube rows cap buffer (axis, label, 0) bound inLabel (by norm_num)
  apply composed_rank tubeMap _ param base hp bound cs.self_of_nhds ci
  have near : ∀ᶠ p : ℝ × ℝ in 𝓝 base, p.1 ^ 2 < 1 := (isOpen_lt (continuous_fst.pow 2) continuous_const).mem_nhds bound
  filter_upwards [near] with p h
  simp only [Function.comp_apply, tubeMap, center_chart]
  exact foot_is_packed hp tube rows cap buffer h p.2

private theorem rank_of_param {physical : (ℝ × ℝ) → Vec 4} {reparam : (ℝ × ℝ) → ℝ × ℝ} {base : ℝ × ℝ}
    (ren : DifferentiableAt ℝ reparam base) (differentiable : DifferentiableAt ℝ physical (reparam base))
    (inj : Injective (fderiv ℝ (physical ∘ reparam) base)) : Injective (fderiv ℝ physical (reparam base)) := by
  rw [fderiv_comp base differentiable ren] at inj
  let derivRe := fderiv ℝ reparam base
  let derivP := fderiv ℝ physical (reparam base)
  change Injective (derivP ∘ derivRe) at inj
  have onto : Surjective derivRe := LinearMap.surjective_of_injective (f := derivRe.toLinearMap) inj.of_comp
  intro x y eq
  obtain ⟨a, rfl⟩ := onto x
  obtain ⟨b, rfl⟩ := onto y
  exact congrArg derivRe (inj eq)

private theorem foot_comp (param : ℝ) (data : MovingData) (rows : BandRows) :
    uncurry (physicalFoot param data rows) = uncurry (dilatedSection param (roundSection data rows)) ∘
      (fun pos : ℝ × ℝ => (sourceBetaSigned data rows pos.1 pos.2, pos.2)) := rfl

private theorem reparam_rank (field : Field (Vec 4)) (beta : Field ℝ) (axis label : ℝ)
    (smoothBeta : ContDiffAt ℝ ∞ (uncurry beta) (axis, label))
    (smoothField : ContDiffAt ℝ ∞ (uncurry field) (beta axis label, label))
    (inj : Injective (fderiv ℝ (uncurry field ∘ (fun p : ℝ × ℝ => (beta p.1 p.2, p.2))) (axis, label))) :
    Injective (fderiv ℝ (uncurry field) (beta axis label, label)) := by
  let reparam := fun p : ℝ × ℝ => (beta p.1 p.2, p.2)
  have rs : ContDiffAt ℝ ∞ reparam (axis, label) := smoothBeta.prodMk contDiffAt_snd
  exact rank_of_param (physical := uncurry field) (reparam := reparam) (rs.differentiableAt (by simp))
    (smoothField.differentiableAt (by simp)) inj

theorem physical_rank {data : MovingData} {param : ℝ} (hp : 0 < param) (tube : BufferedTube data param)
    (rows : BandRows) (cap : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows))
    {axis label : ℝ} (bound : axis ^ 2 < 1) (inLabel : label ∈ FoldedSquareTube.labels) :
    Injective (fderiv ℝ (uncurry (dilatedSection param (roundSection data rows))) (sourceBetaSigned data rows axis label, label)) := by
  have sineNe := ((sourceBetaSigned_sine tube rows cap buffer bound label).trans_gt
    (Real.sqrt_pos.mpr (FoldedCompactAxialInverse.source_facts buffer bound label).1.1)).ne'
  refine reparam_rank (dilatedSection param (roundSection data rows)) (sourceBetaSigned data rows) axis label
    (sourceBetaSigned_smooth tube rows cap buffer bound label) (physical_smooth hp tube rows cap sineNe) ?_
  exact (congrArg (fun f : ℝ × ℝ → Vec 4 => Injective (fderiv ℝ f (axis, label))) (foot_comp param data rows)).mp
    (signedFoot_rank hp tube rows cap buffer bound inLabel)

end Cartan.FoldedPhysicalMeridianRank
