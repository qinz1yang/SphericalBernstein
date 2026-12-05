import Cartan.Spec.folded_slab_smooth_ray_map
import Cartan.Lib.FoldedCubicLevelInverse
import Cartan.Lib.FoldedCubicNormalCoefficients
import Cartan.Lib.FoldedCubicMatrixRay

noncomputable section

open Set
open scoped ContDiff

namespace Cartan.Proof

open Folded FoldedCubicMeridianFrame FoldedCubicNormalCoefficients FoldedCubicMatrixRay

theorem folded_slab_smooth_ray_map : Cartan.Spec.folded_slab_smooth_ray_map := by
  intro data param positive tube rows cap
  dsimp only
  intro buffer
  have regular : ∀ band, ContDiff ℝ ∞ (rows band) := fun band => (cap band).1
  let points := sectionSlice (roundSection data rows)
  let raw := FoldedCubicLevelInverse.raw data rows
  let center := fun site : Plane => normalize site.2 (raw site)
  have centerPlace (time label : ℝ) : place label (center (time, phase label)) = points time label :=
    (place_normalize label _).trans (FoldedCubicLevelInverse.slice_eq data rows time label).symm
  have cs : ContDiffOn ℝ ∞ center strip := by
    apply normalize_smooth (FoldedCubicLevelInverse.raw_smooth tube regular buffer)
    rintro ⟨time, value⟩ member
    obtain ⟨label, valid, rfl⟩ := exists_phase member.2
    apply positive_of_direction
    rw [← FoldedCubicLevelInverse.slice_eq]
    exact (FoldedEndpointAngularFrame.log_slice tube regular buffer time valid).2
  let crossField := fun site : Plane => normalRaw site.2 (center site) (slope center site)
  let normal := fun site : Plane => normalize site.2 (crossField site)
  have crossPlace (time label : ℝ) :
      crossVec (points time label) (deriv (points time) label) = place label (crossField (time, phase label)) := by
    simpa only [centerPlace] using cross_eq cs time label
  have normalPlace (time label : ℝ) : place label (normal (time, phase label)) = sliceNormal points time label := by
    change place label (normalize _ _) = direction (crossVec (points time label) (deriv (points time) label))
    rw [place_normalize, crossPlace]
  have ns : ContDiffOn ℝ ∞ normal strip := by
    apply normalize_smooth (FoldedCubicNormalCoefficients.raw_smooth cs)
    rintro ⟨time, value⟩ member
    obtain ⟨label, valid, rfl⟩ := exists_phase member.2
    apply positive_of_direction
    change ‖direction (place label (crossField (time, phase label)))‖ = 1
    rw [← crossPlace]
    exact (FoldedEndpointAngularFrame.log_normal tube regular buffer time valid).2.1
  refine ⟨forwardOf param center normal, ?_, forward_smooth positive cs ns⟩
  intro time _ label valid offset _ rotation
  constructor
  · change ‖BindingLevelRayDifferential.meridianEmbedding rotation (parallelSlice points time label offset)‖ = 1
    rw [(BindingLevelRayDifferential.meridianEmbedding rotation).norm_map]
    exact FoldedEndpointAngularFrame.parallel_unit tube regular buffer time valid offset
  · intro scale scalePos
    rw [forward_ray param center normal time label offset rotation scalePos, centerPlace, normalPlace]
    rfl

end Cartan.Proof
