import Cartan.Spec.folded_zero_ray_distance_gradient
import Cartan.Lib.PresentedSlabRayFrame

namespace Cartan.Proof

theorem folded_zero_ray_distance_gradient : Cartan.Spec.folded_zero_ray_distance_gradient := by
  intro param positive sectionMap regular height graph model logq radial label valid rotation
  refine (PresentedSlabRayFrame.distance_gradient (angle := 0) model positive regular radial valid
    (by norm_num) rotation).trans ?_
  simp only [PresentedSlabRayFrame.unitRay, FoldedContactGram.ray, Real.sin_zero, Real.cos_zero,
    neg_zero, zero_smul, one_smul, zero_add] <;> rfl

end Cartan.Proof
