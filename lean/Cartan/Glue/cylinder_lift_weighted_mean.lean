import Cartan.Spec.cylinder_lift_weighted_mean
import Cartan.Spec.cylinder_lift_orthogonal_slice_germs
import Cartan.Spec.cylinder_lift_slice_conormal
import Cartan.Spec.cylinder_fixed_direction_slice_trace
import Cartan.Spec.cylinder_unit_orbit_slice_trace
import Cartan.Spec.round_orthogonal_slices_trace_sum
import Cartan.Spec.round_spherical_patch_one_conormal

namespace Cartan.Glue

open Cartan.Round Cartan.Cylinder

private theorem mem_of_patch_at {dim amb : ℕ} {patch : Patch dim amb} {surface : Set (Space amb)}
    {point : Space amb} (atPoint : patch.At surface point) : point ∈ surface := by
  obtain ⟨baseEq, params, baseMem, _, _, _, _, neighborhood, _, imageEq⟩ := atPoint
  have member : point ∈ patch.chart '' params := ⟨patch.base, baseMem, baseEq⟩
  rw [imageEq] at member
  exact member.1

private theorem sum_zero_iff_drift (fiberDim : ℕ) (time component curvature : ℝ) :
    Real.cosh time * ((fiberDim : ℝ) * (Real.tanh time - (Real.tanh time)⁻¹) * component) +
      Real.cosh time * (curvature + 5 * Real.tanh time * component) = 0 ↔
        curvature = drift (fiberDim + 1) time * component := by
  have factor : Real.cosh time * ((fiberDim : ℝ) * (Real.tanh time - (Real.tanh time)⁻¹) * component) +
      Real.cosh time * (curvature + 5 * Real.tanh time * component) =
      Real.cosh time * (curvature - drift (fiberDim + 1) time * component) := by
    simp only [drift, Nat.cast_add, Nat.cast_one, div_eq_mul_inv]
    ring
  rw [factor]
  simp [(Real.cosh_pos time).ne', sub_eq_zero]

theorem cylinder_lift_weighted_mean :
    Cartan.Spec.cylinder_lift_orthogonal_slice_germs →
    Cartan.Spec.cylinder_lift_slice_conormal →
    Cartan.Spec.cylinder_fixed_direction_slice_trace →
    Cartan.Spec.cylinder_unit_orbit_slice_trace →
    Cartan.Spec.round_orthogonal_slices_trace_sum →
    Cartan.Spec.round_spherical_patch_one_conormal →
    Cartan.Spec.cylinder_lift_weighted_mean := by
  intro geometry conormal horizontalTrace orbitTrace sumTrace normalTest dim bound
  cases dim with
  | zero => omega
  | succ fiberDim =>
    intro coordinates domain equation openDomain smoothEquation nonzero quotientRegular liftRegular
    obtain ⟨onSphere, slices⟩ := geometry fiberDim coordinates domain equation
    have atLift (point : Space 7) (member : point ∈ levels domain equation) (patch : Patch 5 7)
        (atPoint : patch.At (levels domain equation) point) (direction : Space (fiberDim + 1))
        (unit : ‖direction‖ = 1) (target : Patch (fiberDim + 5) (fiberDim + 1 + 6))
        (atTarget : target.At (liftedLevel (fiberDim + 1) domain equation)
          (location (axial point) (horizontal point) direction)) :
        (∀ normal, NormalAt target normal → mean target.chart target.base normal = 0) ↔
          mean patch.chart patch.base (productGradient equation point) =
            drift (fiberDim + 1) (axial point) * axial (productGradient equation point) := by
      obtain ⟨fiber, atFiber, orthogonal⟩ := slices point member patch atPoint direction unit
      obtain ⟨radial, quotientPerp, liftedNe, positionPerp, orbitPerp, horizontalPerp⟩ :=
        conormal _ _ domain equation openDomain smoothEquation point member (nonzero point member)
          patch atPoint direction fiber unit atFiber
      obtain ⟨targetPerp, traceEq⟩ :=
        sumTrace fiberDim 5 _ _ _ _ _ target orthogonal atTarget _ orbitPerp horizontalPerp
      refine (normalTest _ _ onSphere _ target atTarget _ liftedNe positionPerp targetPerp).trans ?_
      rw [traceEq, orbitTrace _ _ point member.2.1 direction fiber atFiber _,
        horizontalTrace _ domain equation point member patch atPoint direction unit _ radial quotientPerp]
      exact sum_zero_iff_drift fiberDim _ _ _
    constructor
    · intro minimal point member patch atPoint
      let direction := axis (Fin.last fiberDim)
      have unit : ‖direction‖ = 1 := by simp [direction, axis, EuclideanSpace.norm_single]
      have inLift : location (axial point) (horizontal point) direction ∈
          liftedLevel (fiberDim + 1) domain equation := ⟨point, member, direction, unit, rfl⟩
      obtain ⟨target, atTarget⟩ := liftRegular _ inLift
      exact (atLift point member patch atPoint direction unit target atTarget).mp (minimal _ target atTarget)
    · intro weighted locationPoint target atTarget
      obtain ⟨point, member, direction, unit, rfl⟩ := mem_of_patch_at atTarget
      obtain ⟨patch, atPoint⟩ := quotientRegular point member
      exact (atLift point member patch atPoint direction unit target atTarget).mpr (weighted point member patch atPoint)

end Cartan.Glue
