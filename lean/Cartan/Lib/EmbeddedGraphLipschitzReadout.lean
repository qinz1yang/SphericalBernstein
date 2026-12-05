import Cartan.Lib.EmbeddedPatchGerms

noncomputable section

open Set Filter Function Asymptotics Topology
open scoped ContDiff NNReal

namespace Cartan.EmbeddedGraphLipschitzReadout

variable {Base : Type*} [NormedAddCommGroup Base] [NormedSpace ℝ Base] [CompleteSpace Base]

theorem smooth_of_patch {dim amb : ℕ} {surface : Set (Round.Space amb)} {patch : Round.Patch dim amb}
    {place : Base × ℝ → Round.Space amb} {height : Base → ℝ} {base : Base}
    (regular : ContDiffAt ℝ ∞ place (base, height base)) (continuous : ContinuousAt height base)
    (graph : ∀ᶠ point in 𝓝 base, place (point, height point) ∈ surface)
    (chart : patch.At surface (place (base, height base)))
    {readout : Round.Space amb → ℝ} {constant : ℝ≥0} {region : Set (Round.Space amb)}
    (near : region ∈ 𝓝 (place (base, height base))) (bound : LipschitzOnWith constant readout region)
    (vanishes : ∀ᶠ point in 𝓝[surface] (place (base, height base)), readout point = 0)
    (reads : ∀ᶠ amount in 𝓝 (height base), readout (place (base, amount)) = amount - height base) :
    ContDiffAt ℝ ∞ height base := by
  let site := (base, height base)
  let focus := place site
  obtain ⟨center, domain, inside, parametrizes⟩ := chart
  obtain ⟨recover, smooth, value, fixed⟩ := EmbeddedPatchGerms.ambient_coordinates parametrizes inside
  rw [center] at smooth value fixed
  let retract := patch.chart ∘ recover
  have rvalue : retract focus = focus := (congrArg patch.chart value).trans center
  have chartS := parametrizes.2.1.contDiffAt (parametrizes.1.mem_nhds inside)
  have retractS : ContDiffAt ℝ ∞ retract focus := (value.symm ▸ chartS).comp focus smooth.self_of_nhds
  have retractMaps : Tendsto retract (𝓝 focus) (𝓝[surface] focus) := by
    have back : Tendsto recover (𝓝 focus) (𝓝 patch.base) := value ▸ smooth.self_of_nhds.continuousAt.tendsto
    have result := (EmbeddedPatchGerms.chart_tendstoWithin parametrizes inside).comp back
    rwa [center] at result
  let residual := fun pair => place pair - retract (place pair)
  have resS : ContDiffAt ℝ ∞ residual site := regular.sub (retractS.comp site regular)
  have resZero : residual site = 0 := sub_eq_zero.mpr rvalue.symm
  have placeGraph : Tendsto (fun point => place (point, height point)) (𝓝 base) (𝓝[surface] focus) :=
    tendsto_nhdsWithin_iff.mpr ⟨regular.continuousAt.tendsto.comp (continuousAt_id.prodMk continuous).tendsto, graph⟩
  have resGraph : ∀ᶠ point in 𝓝 base, residual (point, height point) = 0 :=
    (placeGraph.eventually fixed).mono fun _ equal => sub_eq_zero.mpr equal.symm
  let vertical := fderiv ℝ residual site (0, 1)
  have vne : vertical ≠ 0 := by
    intro hzero
    have line : HasDerivAt (fun amount : ℝ => (base, amount)) (0, 1) (height base) :=
      (hasDerivAt_const (height base) base).prodMk (hasDerivAt_id _)
    have diff := (resS.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (height base) line
    change HasDerivAt (fun amount => residual (base, amount)) vertical (height base) at diff
    have small := (hzero ▸ diff).isLittleO
    simp only [show residual (base, height base) = 0 from resZero, sub_zero, smul_zero] at small
    have tends : Tendsto (fun amount => place (base, amount)) (𝓝 (height base)) (𝓝 focus) :=
      regular.continuousAt.comp line.continuousAt
    have estimate : (fun amount => amount - height base) =O[𝓝 (height base)]
        (fun amount => residual (base, amount)) := by
      apply isBigO_iff.mpr ⟨(constant : ℝ), ?_⟩
      filter_upwards [reads, tends.eventually near, (retractMaps.comp tends).eventually vanishes,
        tends.eventually ((rvalue ▸ retractS.continuousAt.tendsto).eventually near)] with amount eq mem zero mem'
      change readout (retract (place (base, amount))) = 0 at zero
      simpa only [dist_eq_norm, eq, zero, sub_zero, residual] using bound.dist_le_mul _ mem _ mem'
    have bad : HasDerivAt id (0 : ℝ) (height base) := by
      apply HasDerivAt.of_isLittleO
      simpa only [id_eq, smul_zero, sub_zero] using estimate.trans_isLittleO small
    exact zero_ne_one (bad.unique (hasDerivAt_id _))
  obtain ⟨index, nonzero⟩ : ∃ index, vertical index ≠ 0 := by
    by_contra! allZero
    exact vne (by ext index; exact allZero index)
  let proj := EuclideanSpace.proj index (𝕜 := ℝ)
  let equation := proj ∘ residual
  have eqS : ContDiffAt ℝ ∞ equation site := proj.contDiff.contDiffAt.comp site resS
  let partialMap := fderiv ℝ equation site ∘L ContinuousLinearMap.inr ℝ Base ℝ
  have along : HasFDerivAt (fun amount => equation (base, amount)) partialMap (height base) :=
    (eqS.differentiableAt (by simp)).hasFDerivAt.comp _ (hasFDerivAt_prodMk_right ..)
  have nz : deriv (fun amount => equation (base, amount)) (height base) ≠ 0 := by
    rw [along.hasDerivAt.deriv]
    change fderiv ℝ (proj ∘ residual) site (0, 1) ≠ 0
    rw [fderiv_comp site proj.differentiableAt (resS.differentiableAt (by simp)), proj.fderiv]
    exact nonzero
  have invertible : partialMap.IsInvertible :=
    ⟨_, (along.differentiableAt.hasDerivAt.hasFDerivAt_equiv nz).unique along⟩
  have graphCont : ContinuousAt (fun point => (point, height point)) base := continuousAt_id.prodMk continuous
  apply (eqS.contDiffAt_implicitFunction (by simp) invertible).congr_of_eventuallyEq
  filter_upwards [graphCont.tendsto.eventually (eqS.eventually_apply_eq_iff_implicitFunction (by simp) invertible), resGraph]
    with point unique equal
  exact (unique.mp (congrArg proj (equal.trans resZero.symm))).symm

end Cartan.EmbeddedGraphLipschitzReadout
