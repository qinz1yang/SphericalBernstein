import Cartan.Spec.axial_affine_gaussian_force_criterion
import Cartan.Spec.axial_gaussian_affine_patch_transport
import Cartan.Spec.axial_gaussian_affine_weighted_trace
import Cartan.Spec.gaussian_weighted_trace_patch_independence
import Cartan.Spec.gaussian_stationary_weighted_trace_criterion

namespace Cartan.Glue

theorem axial_affine_gaussian_force_criterion :
    Cartan.Spec.axial_gaussian_affine_patch_transport →
    Cartan.Spec.axial_gaussian_affine_weighted_trace →
    Cartan.Spec.gaussian_weighted_trace_patch_independence →
    Cartan.Spec.gaussian_stationary_weighted_trace_criterion →
    Cartan.Spec.axial_affine_gaussian_force_criterion := by
  intro transport trace changePatch variation surface normal regular unitNormal
  let project := fun point => (Real.sqrt 3 / Cartan.Round.axial point) • Cartan.Round.horizontal point
  have selected (point) (member : point ∈ Cartan.Axial.positivePart surface) :
      (Cartan.Round.patchAt 5 (Cartan.Round.inSpace surface) point).At
        (Cartan.Round.inSpace surface) point := by
    have existsPatch := regular point member.1
    rw [Cartan.Round.patchAt, dite_eq_left existsPatch]
    exact existsPatch.choose_spec
  have imageRegular : Cartan.Round.Regular 5 (Cartan.Axial.gaussianImage surface) := by
    intro imagePoint imageMember
    obtain ⟨point, member, rfl⟩ := (transport surface).1 imageMember
    exact ⟨_, (transport surface).2 point member _ (selected point member)⟩
  rw [variation _ imageRegular]
  have localCriterion (point) (member : point ∈ Cartan.Axial.positivePart surface) :
      let source := Cartan.Round.patchAt 5 (Cartan.Round.inSpace surface) point
      let target : Cartan.Round.Patch 5 6 := ⟨project ∘ source.chart, source.base⟩
      let affineNormal := (Real.sqrt (1 - Cartan.Round.axial (normal point) ^ 2))⁻¹ •
        Cartan.Round.horizontal (normal point)
      target.At (Cartan.Axial.gaussianImage surface) (project point) ∧
        ‖affineNormal‖ = 1 ∧
        (∀ index, @inner ℝ _ _ (Cartan.Round.first target.chart target.base index) affineNormal = 0) ∧
        (Cartan.Round.mean target.chart target.base affineNormal +
          @inner ℝ _ _ (project point) affineNormal = 0 ↔
            Cartan.Axial.force 0 surface normal point = 0) := by
    dsimp only
    have patch := selected point member
    obtain ⟨lengthPos, unit, orthogonal, weighted⟩ := trace surface point member _ patch
      (normal point) (unitNormal.2 point _ patch)
    dsimp only at weighted unit orthogonal lengthPos
    refine ⟨(transport surface).2 point member _ patch, unit, orthogonal, ?_⟩
    change Cartan.Round.mean _ _ _ + @inner ℝ _ _ (project point) _ = 0 ↔
      Cartan.Axial.forceAt 0 _ (normal point) = 0
    let source := Cartan.Round.patchAt 5 (Cartan.Round.inSpace surface) point
    let affineNormal := (Real.sqrt (1 - Cartan.Round.axial (normal point) ^ 2))⁻¹ •
      Cartan.Round.horizontal (normal point)
    change Cartan.Round.mean (project ∘ source.chart) source.base affineNormal +
      @inner ℝ _ _ (project (source.chart source.base)) affineNormal = _ at weighted
    rw [congrArg project patch.1] at weighted
    rw [weighted, mul_eq_zero]
    have sqrtThreePos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
    exact or_iff_right (ne_of_gt (div_pos member.2 (mul_pos sqrtThreePos lengthPos)))
  constructor
  · intro allPatches point member
    obtain ⟨targetAt, unit, orthogonal, equivalence⟩ := localCriterion point member
    exact equivalence.mp (allPatches (project point) _ targetAt _ unit orthogonal)
  · intro allForces imagePoint target targetAt affineNormal unit orthogonal
    obtain ⟨point, member, equality⟩ := (transport surface).1
      (show imagePoint ∈ Cartan.Axial.gaussianImage surface from by
        obtain ⟨baseImage, domain, baseMember, _, _, _, _, neighborhood, _, imageEq⟩ := targetAt
        have inImage : imagePoint ∈ target.chart '' domain := ⟨target.base, baseMember, baseImage⟩
        rw [imageEq] at inImage
        exact inImage.1)
    change project point = imagePoint at equality
    subst imagePoint
    obtain ⟨sourceAt, sourceUnit, sourceOrthogonal, equivalence⟩ := localCriterion point member
    exact (changePatch _ _ _ _ sourceAt targetAt _ _ sourceUnit sourceOrthogonal unit orthogonal).mp
      (equivalence.mpr (allForces point member))

end Cartan.Glue
