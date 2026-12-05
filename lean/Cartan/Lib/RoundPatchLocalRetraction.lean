import Cartan.Lib.RoundPatchCalculus

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Cartan.Round

variable {dim amb : ℕ} {surface : Set (Space amb)} {point : Space amb} {patch : Patch dim amb}

theorem Patch.At.smoothAt (hp : patch.At surface point) : ContDiffAt ℝ ∞ patch.chart patch.base := by
  obtain ⟨_, domain, hb, hd, hs, _⟩ := hp
  exact hs.contDiffAt (hd.mem_nhds hb)

theorem Patch.At.derivative_injective (hp : patch.At surface point) :
    Function.Injective (fderiv ℝ patch.chart patch.base) := by
  obtain ⟨_, domain, hb, _, _, hi, _⟩ := hp
  exact hi _ hb

theorem Patch.At.locally_mem (hp : patch.At surface point) : ∀ᶠ base in 𝓝 patch.base, patch.chart base ∈ surface := by
  obtain ⟨_, domain, hb, hd, _, _, _, neighborhood, _, he⟩ := hp
  filter_upwards [hd.mem_nhds hb] with base hbase
  exact ((he ▸ (mem_image_of_mem patch.chart hbase)) : patch.chart base ∈ surface ∩ neighborhood).1

theorem Patch.At.coordinateRetraction (hp : patch.At surface point) :
    ∃ inv : Space amb → Space dim, inv point = patch.base ∧ ContDiffAt ℝ ∞ inv point ∧
      ∀ᶠ target in 𝓝[surface] point, patch.chart (inv target) = target := by
  obtain ⟨rfl, domain, hb, hd, hs, hi, he, neighborhood, ho, him⟩ := hp
  let derivMap := fderiv ℝ patch.chart patch.base
  obtain ⟨left, hleft⟩ := derivMap.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (hi _ hb))
  let proj := left.toContinuousLinearMap
  have hchart := hs.contDiffAt (hd.mem_nhds hb)
  have hcomp : ContDiffAt ℝ ∞ (proj ∘ patch.chart) patch.base := proj.contDiff.contDiffAt.comp _ hchart
  have hderiv : HasFDerivAt (proj ∘ patch.chart) ((ContinuousLinearEquiv.refl ℝ (Space dim)) : Space dim →L[ℝ] Space dim) patch.base := by
    convert proj.hasFDerivAt.comp patch.base (hchart.differentiableAt (by simp)).hasFDerivAt using 1
    apply ContinuousLinearMap.ext
    intro vec
    exact (LinearMap.congr_fun hleft vec).symm
  let inv := hcomp.localInverse hderiv (by simp)
  have hlocal : ∀ᶠ base in 𝓝 patch.base, inv (proj (patch.chart base)) = base :=
    (hcomp.hasStrictFDerivAt' hderiv (by simp)).eventually_left_inverse
  have hinv : ContDiffAt ℝ ∞ inv (proj (patch.chart patch.base)) := hcomp.to_localInverse hderiv (by simp)
  refine ⟨inv ∘ proj, hlocal.self_of_nhds, hinv.comp (patch.chart patch.base) proj.contDiff.contDiffAt, ?_⟩
  let origin : domain := ⟨patch.base, hb⟩
  have hevent : ∀ᶠ base : domain in 𝓝 origin, inv (proj (patch.chart base)) = base :=
    (continuous_subtype_val.continuousAt (x := origin)).tendsto.eventually (p := fun base => inv (proj (patch.chart base)) = base) hlocal
  rw [he.isInducing.nhds_eq_comap origin] at hevent
  obtain ⟨nearby, hnear, hgood⟩ := Filter.mem_comap.mp hevent
  have hmem : patch.chart patch.base ∈ neighborhood :=
    ((him ▸ mem_image_of_mem patch.chart hb) : patch.chart patch.base ∈ surface ∩ neighborhood).2
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [hnear, ho.mem_nhds hmem] with target ht hn hsurf
  obtain ⟨base, hbase, rfl⟩ := him.symm ▸ (show target ∈ surface ∩ neighborhood from ⟨hsurf, hn⟩)
  exact congrArg patch.chart (hgood (show (⟨base, hbase⟩ : domain) ∈ (fun pos : domain => patch.chart pos) ⁻¹' nearby from ht))

end Cartan.Round
