import Cartan.Lib.RoundPatchCalculus

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Cartan.PatchFieldExtension

open Cartan.Round

variable {dim amb : ℕ} {surface : Set (Space amb)} {point : Space amb} {patch : Patch dim amb}

theorem map_chart_nhds (hp : patch.At surface point) :
    map patch.chart (𝓝 patch.base) = 𝓝[surface] point := by
  obtain ⟨rfl, domain, hb, hopen, _, _, embed, region, hregion, himage⟩ := hp
  let base : domain := ⟨patch.base, hb⟩
  have inRegion : patch.chart patch.base ∈ region :=
    (himage ▸ (show patch.chart patch.base ∈ patch.chart '' domain from ⟨_, hb, rfl⟩)).2
  have h := embed.map_nhds_eq base
  rw [show range (fun coord : domain => patch.chart coord.val) = patch.chart '' domain from
    (image_eq_range _ _).symm] at h
  rw [himage, ← nhdsWithin_restrict _ inRegion hregion] at h
  rw [← hopen.isOpenEmbedding_subtypeVal.map_nhds_eq base, Filter.map_map]
  exact h

theorem exists_smooth_extension {Target : Type*} [NormedAddCommGroup Target] [NormedSpace ℝ Target]
    {field : Space amb → Target} (hp : patch.At surface point)
    (hs : ContDiffAt ℝ ∞ (field ∘ patch.chart) patch.base) :
    ∃ ambient : Space amb → Target, ContDiffAt ℝ ∞ ambient point ∧
      ambient =ᶠ[𝓝[surface] point] field := by
  obtain ⟨hpoint, domain, hb, data⟩ := hp
  subst point
  have hchart := data.2.1.contDiffAt (data.1.mem_nhds hb)
  let deriv := fderiv ℝ patch.chart patch.base
  let proj := deriv.toLinearMap.leftInverse.toContinuousLinearMap
  let coord := proj ∘ patch.chart
  have hcoord : ContDiffAt ℝ ∞ coord patch.base := proj.contDiff.contDiffAt.comp _ hchart
  have hderiv : HasFDerivAt coord (ContinuousLinearEquiv.refl ℝ (Space dim) : _ →L[ℝ] _) patch.base := by
    have chain := proj.hasFDerivAt.comp patch.base (hchart.differentiableAt (by simp)).hasFDerivAt
    convert chain using 1
    ext vector : 1
    exact (deriv.toLinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr (data.2.2.1 _ hb)) vector).symm
  let inv := hcoord.localInverse hderiv (by simp)
  let recover := inv ∘ proj
  have recoverBase : recover (patch.chart patch.base) = patch.base := hcoord.localInverse_apply_image hderiv (by simp)
  have recoverSmooth : ContDiffAt ℝ ∞ recover (patch.chart patch.base) :=
    ContDiffAt.comp (f := proj) (g := inv) (patch.chart patch.base)
      (hcoord.to_localInverse hderiv (by simp)) proj.contDiff.contDiffAt
  refine ⟨(field ∘ patch.chart) ∘ recover, ?_, ?_⟩
  · apply ContDiffAt.comp _ _ recoverSmooth
    rwa [recoverBase]
  · rw [← map_chart_nhds (show patch.At surface (patch.chart patch.base) from ⟨rfl, domain, hb, data⟩)]
    let chartEquiv := hcoord.toOpenPartialHomeomorph coord hderiv (by simp)
    change ∀ᶠ param in 𝓝 patch.base, (field ∘ patch.chart) (recover (patch.chart param)) = (field ∘ patch.chart) param
    filter_upwards [show chartEquiv.source ∈ 𝓝 patch.base from
      chartEquiv.open_source.mem_nhds (hcoord.mem_toOpenPartialHomeomorph_source hderiv (by simp))] with coord hmem
    exact congrArg (field ∘ patch.chart) (chartEquiv.left_inv hmem)

end Cartan.PatchFieldExtension
