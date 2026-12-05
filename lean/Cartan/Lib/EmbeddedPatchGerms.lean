import Cartan.Lib.NormalTubeInverse
import Cartan.Lib.NormalTubePatch

noncomputable section

open Set Filter Topology Cartan.Round
open scoped ContDiff InnerProductSpace

namespace Cartan.EmbeddedPatchGerms

variable {dim amb : ℕ} {surface : Set (Space amb)} {chart : Space dim → Space amb}
  {domain : Set (Space dim)} {base : Space dim}

theorem chart_mapsTo (param : ParametrizesOn surface chart domain) : MapsTo chart domain surface := by
  obtain ⟨region, _, imageEq⟩ := param.2.2.2.2
  intro coord inside
  have mem := mem_image_of_mem chart inside
  rw [imageEq] at mem
  exact mem.1

theorem chart_image_mem (param : ParametrizesOn surface chart domain) (inside : base ∈ domain)
    {piece : Set (Space dim)} (near : piece ∈ 𝓝 base) : chart '' piece ∈ 𝓝[surface] chart base := by
  obtain ⟨opened, _, _, emb, region, openRegion, imageEq⟩ := param
  obtain ⟨small, sub, openSmall, memSmall⟩ := mem_nhds_iff.mp near
  let smallSub : Set domain := {coord | (coord : Space dim) ∈ small}
  have openSub : IsOpen smallSub := openSmall.preimage continuous_subtype_val
  obtain ⟨ambient, openAmbient, preimageEq⟩ := emb.isInducing.isOpen_iff.mp openSub
  have memAmbient : chart base ∈ ambient := by
    have h : (⟨base, inside⟩ : domain) ∈ smallSub := memSmall
    rwa [← preimageEq] at h
  have memRegion : chart base ∈ region := by
    have h := mem_image_of_mem chart inside
    rw [imageEq] at h
    exact h.2
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds ((openAmbient.inter openRegion).mem_nhds ⟨memAmbient, memRegion⟩)]
    with point onSurface inOpen
  obtain ⟨coord, inDomain, rfl⟩ := imageEq.symm ▸ (show point ∈ surface ∩ region from ⟨onSurface, inOpen.2⟩)
  have h : (⟨coord, inDomain⟩ : domain) ∈ smallSub := by
    rw [← preimageEq]; exact inOpen.1
  exact ⟨coord, sub h, rfl⟩

theorem chart_tendstoWithin (param : ParametrizesOn surface chart domain) (inside : base ∈ domain) :
    Tendsto chart (𝓝 base) (𝓝[surface] chart base) := by
  apply tendsto_nhdsWithin_iff.mpr
  exact ⟨(param.2.1.contDiffAt (param.1.mem_nhds inside)).continuousAt,
    Filter.mem_of_superset (param.1.mem_nhds inside) (fun coord hc => chart_mapsTo param hc)⟩

theorem ambient_coordinates (param : ParametrizesOn surface chart domain) (inside : base ∈ domain) :
    ∃ recover : Space amb → Space dim, (∀ᶠ point in 𝓝 (chart base), ContDiffAt ℝ ∞ recover point) ∧
      recover (chart base) = base ∧
      (∀ᶠ point in 𝓝[surface] chart base, chart (recover point) = point) := by
  let differential := fderiv ℝ chart base
  obtain ⟨left, inverseEq⟩ := differential.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (param.2.2.1 base inside))
  let proj := left.toContinuousLinearMap
  have compEq : proj.comp differential = ContinuousLinearMap.id ℝ (Space dim) := by
    ext1 vec
    exact DFunLike.congr_fun inverseEq vec
  have chartDiff := (param.2.1.contDiffAt (param.1.mem_nhds inside)).differentiableAt (by simp)
  have deriv : HasFDerivAt (proj ∘ chart) (ContinuousLinearEquiv.refl ℝ (Space dim) :
      Space dim →L[ℝ] Space dim) base := by
    exact (proj.hasFDerivAt.comp base chartDiff.hasFDerivAt).congr_fderiv compEq
  obtain ⟨small, openSmall, memSmall, _, _, imageOpen, inverse, leftEq, smooth⟩ :=
    NormalTube.exists_open_inverse param.1 (proj.contDiff.comp_contDiffOn param.2.1) inside _ deriv
  let recover := inverse ∘ proj
  refine ⟨recover, ?_, leftEq base memSmall, ?_⟩
  · have opened := imageOpen small Subset.rfl openSmall
    filter_upwards [proj.continuous.continuousAt.preimage_mem_nhds
      (opened.mem_nhds (mem_image_of_mem _ memSmall))] with point hp
    exact (smooth.contDiffAt (opened.mem_nhds hp)).comp point proj.contDiff.contDiffAt
  · filter_upwards [chart_image_mem param inside (openSmall.mem_nhds memSmall)] with point hp
    obtain ⟨coord, hc, rfl⟩ := hp
    change chart (inverse ((proj ∘ chart) coord)) = chart coord
    rw [leftEq coord hc]

theorem conormal_equation (param : ParametrizesOn surface chart domain) (inside : base ∈ domain)
    (normal : Space amb) (perp : ∀ idx, ⟪first chart base idx, normal⟫_ℝ = 0) :
    ∃ equation : Space amb → ℝ, (∀ᶠ point in 𝓝 (chart base), ContDiffAt ℝ ∞ equation point) ∧
      (∀ᶠ point in 𝓝[surface] chart base, equation point = 0) ∧
      ∀ vec, fderiv ℝ equation (chart base) vec = ⟪vec, normal⟫_ℝ := by
  obtain ⟨recover, smooth, recoverBase, eqNear⟩ := ambient_coordinates param inside
  let pairing := innerSL ℝ normal
  let equation := pairing ∘ (fun point => point - chart (recover point))
  have chartSmooth := param.2.1.contDiffAt (param.1.mem_nhds inside)
  have hc : ContDiffAt ℝ ∞ chart (recover (chart base)) := recoverBase.symm ▸ chartSmooth
  have nearDomain : ∀ᶠ point in 𝓝 (chart base), recover point ∈ domain :=
    smooth.self_of_nhds.continuousAt.preimage_mem_nhds (param.1.mem_nhds (recoverBase.symm ▸ inside))
  refine ⟨equation, ?_, ?_, ?_⟩
  · filter_upwards [nearDomain, smooth] with point inDomain smoothAt
    exact pairing.contDiff.contDiffAt.comp _ (contDiffAt_id.sub
      ((param.2.1.contDiffAt (param.1.mem_nhds inDomain)).comp _ smoothAt))
  · filter_upwards [eqNear] with point hp
    simp [equation, hp]
  · intro vec
    have deriv := pairing.hasFDerivAt.comp (chart base) ((hasFDerivAt_id (chart base)).sub
      ((hc.differentiableAt (by simp)).hasFDerivAt.comp _ (smooth.self_of_nhds.differentiableAt (by simp)).hasFDerivAt))
    rw [show fderiv ℝ equation (chart base) = _ from deriv.fderiv]
    change ⟪normal, vec - fderiv ℝ chart (recover (chart base)) (fderiv ℝ recover (chart base) vec)⟫_ℝ = _
    rw [real_inner_comm, inner_sub_left, recoverBase, NormalTube.clm_apply_eq_sum, sum_inner]
    unfold first at perp
    simp [real_inner_smul_left, perp]

end Cartan.EmbeddedPatchGerms
