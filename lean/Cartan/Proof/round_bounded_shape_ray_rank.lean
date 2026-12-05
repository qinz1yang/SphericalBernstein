import Cartan.Spec.round_bounded_shape_ray_rank
import Cartan.Proof.round_bounded_shape_ray_rank.Differential
import Cartan.Proof.round_bounded_shape_ray_rank.Kernel

open Manifold Set
open scoped ContDiff Manifold InnerProductSpace

namespace Cartan.Proof

theorem round_bounded_shape_ray_rank : Cartan.Spec.round_bounded_shape_ray_rank := by
  intro dim base normal frame control pair strip
  let position : Sphere (dim + 4) → Vec (dim + 6) := fun site => (base site).val
  let field : Sphere (dim + 4) → Vec (dim + 6) := fun site => normal (position site)
  have frameData (site : Sphere (dim + 4)) :
      ‖field site‖ = 1 ∧ inner ℝ (position site) (field site) = 0 :=
    frame.unit _ ⟨base site, ⟨site, rfl⟩, rfl⟩
  have nonzeroOrder : Round.smoothOrder ≠ 0 := by simp [Round.smoothOrder]
  have baseDiff := frame.embedded.isImmersion.contMDiff.mdifferentiable nonzeroOrder pair.1
  let : Fact (Module.finrank ℝ (Vec (dim + 6)) = dim + 5 + 1) := ⟨by simp [Vec]⟩
  have inclusionDiff := (contMDiff_coe_sphere (n := dim + 5) (E := Vec (dim + 6))
    (m := (1 : WithTop ℕ∞))).mdifferentiable one_ne_zero (base pair.1)
  have positionDiff : MDifferentiableAt (𝓡 (dim + 4)) 𝓘(ℝ, Vec (dim + 6)) position pair.1 :=
    inclusionDiff.comp pair.1 baseDiff
  have fieldDiff : MDifferentiableAt (𝓡 (dim + 4)) 𝓘(ℝ, Vec (dim + 6)) field pair.1 :=
    frame.smoothNormal.mdifferentiable nonzeroOrder pair.1
  have positionInj : Function.Injective (mfderiv (𝓡 (dim + 4)) 𝓘(ℝ, Vec (dim + 6))
      position pair.1) := by
    change Function.Injective (mfderiv (𝓡 (dim + 4)) 𝓘(ℝ, Vec (dim + 6))
      (Subtype.val ∘ base) pair.1)
    rw [mfderiv_comp pair.1 inclusionDiff baseDiff]
    exact (injective_mvfderiv_subtypeVal_sphere (n := dim + 5) (base pair.1)).comp
      (frame.embedded.isImmersion.mfderiv_injective nonzeroOrder pair.1)
  let deriv := mfderiv ((𝓡 (dim + 4)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Vec (dim + 6))
    (PhysicalSignedTube.rayMap base normal) pair
  have kernel (velocity : TangentSpace ((𝓡 (dim + 4)).prod 𝓘(ℝ, ℝ)) pair)
      (zeroImage : deriv velocity = 0) : velocity = 0 := by
    have vanish := (BoundedShapeRay.ray_formula position field pair positionDiff fieldDiff
      velocity).symm.trans zeroImage
    obtain ⟨heightZero, baseZero⟩ := BoundedShapeRay.kernel_components strip
      ((real_inner_comm _ _).trans (frameData pair.1).2) (frameData pair.1).1
      (frame.perpendicular pair.1 velocity.1)
      (BoundedShapeRay.unit_field_perpendicular field (fun site => (frameData site).1)
        pair.1 fieldDiff velocity.1) (control pair.1 velocity.1) vanish
    exact Prod.ext (positionInj (baseZero.trans (map_zero _).symm)) heightZero
  intro first second equal
  exact sub_eq_zero.mp (kernel (first - second) (by rw [map_sub, equal, sub_self]))

end Cartan.Proof
