import Cartan.Lib.RoundSecondDerivativeRules
import Cartan.Lib.RoundPatchLocalRetraction

noncomputable section

open Set
open scoped ContDiff InnerProductSpace

namespace Cartan.RoundIsometricPatchTrace

open Round

variable {dim amb : ℕ} {surface : Set (Space amb)} {point : Space amb}

def transported (motion : Space amb ≃ₗᵢ[ℝ] Space amb) (patch : Patch dim amb) : Patch dim amb :=
  ⟨motion ∘ patch.chart, patch.base⟩

theorem at_image (motion : Space amb ≃ₗᵢ[ℝ] Space amb) {patch : Patch dim amb}
    (atPoint : patch.At surface point) : (transported motion patch).At (motion '' surface) (motion point) := by
  obtain ⟨baseEq, domain, hb, opened, smooth, immersion, embedding, region, regionOpen, imageEq⟩ := atPoint
  refine ⟨congrArg motion baseEq, domain, hb, opened, motion.contDiff.contDiffOn.comp smooth (mapsTo_univ _ _),
    ?_, motion.toHomeomorph.isEmbedding.comp embedding, motion '' region, motion.toHomeomorph.isOpenMap _ regionOpen, ?_⟩
  · intro arg mem
    have diff := (smooth.contDiffAt (opened.mem_nhds mem)).differentiableAt (by simp)
    change Function.Injective (fderiv ℝ (motion.toContinuousLinearEquiv ∘ patch.chart) arg)
    rw [(motion.toContinuousLinearEquiv.hasFDerivAt.comp arg diff.hasFDerivAt).fderiv]
    exact motion.injective.comp (immersion arg mem)
  · change (fun arg => motion (patch.chart arg)) '' domain = _
    rw [← image_image (f := patch.chart) (g := motion), imageEq, image_inter motion.injective]

theorem normal_image (motion : Space amb ≃ₗᵢ[ℝ] Space amb) {patch : Patch dim amb}
    (smooth : DifferentiableAt ℝ patch.chart patch.base) {normal : Space amb} (hn : NormalAt patch normal) :
    NormalAt (transported motion patch) (motion normal) := by
  refine ⟨(motion.norm_map _).trans hn.1, (motion.inner_map_map ..).trans hn.2.1, fun index => ?_⟩
  have eq := PatchJets.first_linear motion.toLinearIsometry.toContinuousLinearMap smooth index
  exact eq ▸ (motion.inner_map_map ..).trans (hn.2.2 index)

theorem mean_image (motion : Space amb ≃ₗᵢ[ℝ] Space amb) (patch : Patch dim amb)
    (smooth : ContDiffAt ℝ ∞ patch.chart patch.base) (normal : Space amb) :
    mean (transported motion patch).chart patch.base (motion normal) = mean patch.chart patch.base normal := by
  let linear := motion.toLinearIsometry.toContinuousLinearMap
  have metricEq : metric (linear ∘ patch.chart) patch.base = metric patch.chart patch.base := by
    ext row col
    simp only [metric, PatchJets.first_linear linear (smooth.differentiableAt (by simp))]
    exact motion.inner_map_map ..
  have formEq : secondForm (linear ∘ patch.chart) patch.base (motion normal) = secondForm patch.chart patch.base normal := by
    ext row col
    simp only [secondForm, PatchJets.second_linear linear smooth]
    exact motion.inner_map_map ..
  change ((metric (linear ∘ patch.chart) patch.base)⁻¹ * secondForm (linear ∘ patch.chart) patch.base (motion normal)).trace = _
  rw [metricEq, formEq]; rfl

def ZeroAt (dim : ℕ) (surface : Set (Space amb)) (point : Space amb) : Prop :=
  ∀ patch : Patch dim amb, patch.At surface point → ∀ normal, NormalAt patch normal → mean patch.chart patch.base normal = 0

theorem zeroAt_image (motion : Space amb ≃ₗᵢ[ℝ] Space amb) (zero : ZeroAt dim surface point) :
    ZeroAt dim (motion '' surface) (motion point) := by
  intro patch atPoint normal hn
  have back := at_image motion.symm atPoint
  rw [image_image] at back
  simp only [LinearIsometryEquiv.symm_apply_apply, image_id'] at back
  have normalBack := normal_image motion.symm (atPoint.smoothAt.differentiableAt (by simp)) hn
  exact (mean_image motion.symm patch atPoint.smoothAt normal).symm.trans (zero _ back _ normalBack)

end Cartan.RoundIsometricPatchTrace
