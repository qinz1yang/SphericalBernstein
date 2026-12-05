import Cartan.Spec.physical_bochner_gauss_absorption
import Cartan.Lib.GaussFrameAbsorption
import Cartan.Lib.SphericalGaussNormalPlane
import Cartan.Lib.TransverseRayEstimates
import Cartan.Lib.RoundSurfaceBridge

noncomputable section

open scoped InnerProductSpace
open Cartan.EuclidVar.Analysis.GeometricMeasure.Submanifold
open Cartan.PhysicalDistanceBochnerForms Cartan.PhysicalChordGauge

namespace Cartan.Proof

theorem physical_bochner_gauss_absorption : Cartan.Spec.physical_bochner_gauss_absorption := by
  intro dim center normal height distance rows tube gate surface charts coordinate leaves trace energy point member
  let space := tangentSpaceT surface point
  let slope : space := ⟨tangentialGradient surface distance point, Submodule.starProjection_apply_mem ..⟩
  let bend := fderivWithin ℝ (tangentProjectionT surface) surface point
  have small : ‖slope‖ ^ 2 ≤ (1 / 2000 : ℝ) ^ 2 :=
    (le_add_of_nonneg_right (sq_nonneg (160 * distance point))).trans (energy point member)
  have unit : ∀ pos ∈ surface, ‖pos‖ = 1 := fun _ inside => RoundVar.norm_of_mem_inSpace (d := dim + 4) inside
  have radial := SphericalGaussNormalPlane.radial_normal unit point
  have radialPair (vec : space) : ⟪point, (vec : Vec (dim + 6))⟫_ℝ = 0 :=
    (space.mem_orthogonal' point).mp radial vec vec.property
  have rank : Module.finrank ℝ spaceᗮ = 2 := by
    apply Submodule.finrank_add_finrank_orthogonal'
    rw [show Module.finrank ℝ space = 2 * halfDim dim from SphericalGaussNormalPlane.tangent_rank charts.2 member]
    rcases rows with rfl | rfl <;> norm_num [halfDim, Vec]
  obtain ⟨foot, footMem, position⟩ : ∃ foot ∈ Round.inSpace (PhysicalSignedTube.surface dim center),
      Round.normalPoint foot (normal foot) (height foot) = point := by
    obtain ⟨spherePoint, graphMem, equal⟩ := member
    obtain ⟨foot, inside, image⟩ := graphMem
    exact ⟨foot, inside, image.trans equal⟩
  have heightBound : |height foot| ≤ 1 / 320000 := by linarith only [gate.1 foot footMem]
  let ray := Round.normalDirection foot (normal foot) (height foot)
  have radialFrame := TransverseRayEstimates.frame_inner (RoundVar.norm_of_mem_inSpace (d := dim + 4) footMem)
    (tube.unit foot footMem).1 (tube.unit foot footMem).2 (height foot)
  rw [position] at radialFrame
  have rayRead : gradient distance point = ray := by
    rw [← position]
    exact (coordinate.2 foot footMem (height foot) (by linarith only [heightBound])).2
  have raySmall : ‖space.starProjection ray‖ ^ 2 ≤ (1 / 2000 : ℝ) ^ 2 := by rw [← rayRead]; exact small
  have curvatureLimit : curvatureCap dim ≤ 144 := by rcases rows with rfl | rfl <;> norm_num [curvatureCap]
  have curvatureBound : ‖meanCurvatureT surface point‖ ≤ 12 := by
    nlinarith only [(trace.euclidean point member).trans curvatureLimit, norm_nonneg (meanCurvatureT surface point)]
  refine GaussFrameAbsorption.absorb space slope (meanCurvatureT surface point)
    (fderiv ℝ (fderiv ℝ distance) point) bend (fderiv ℝ distance point) small curvatureBound ?_ ?_
  · intro vec
    have leafBound := ((leaves foot footMem).2 (height foot) heightBound).2
    rw [position] at leafBound
    have cap : shapeCap dim ≤ 68 := by rcases rows with rfl | rfl <;> norm_num [shapeCap]
    calc
      _ ≤ _ := leafBound vec slope (radialPair vec) (radialPair slope)
      _ ≤ 68 * ‖(vec : Vec (dim + 6))‖ * ‖(slope : Vec (dim + 6))‖ :=
        mul_le_mul (mul_le_mul cap (SphericalGaussNormalPlane.leaf_contraction radialFrame.1 _)
          (norm_nonneg _) (by norm_num)) (SphericalGaussNormalPlane.leaf_contraction radialFrame.1 _)
          (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))
      _ = _ := by change 68 * ‖vec‖ * ‖slope‖ = 68 * ‖slope‖ * ‖vec‖; ring
  · intro vec
    have normalVector : bend vec slope ∈ spaceᗮ := (space.mem_orthogonal' _).mpr
      ((second_fundamental_form_coreT _ _ surface charts.2).1 point member vec vec.property slope slope.property).2
    have estimate := SphericalGaussNormalPlane.normal_bound rank radial (unit point member) radialFrame.1
      radialFrame.2 raySmall normalVector
    have radialComponent : ⟪point, bend vec slope⟫_ℝ = -⟪vec, slope⟫_ℝ :=
      SphericalGaussNormalPlane.radial_second charts.2 unit member vec.property slope.property
    change ‖bend vec slope‖ ^ 2 ≤ ⟪point, bend vec slope⟫_ℝ ^ 2 + 5 / 4 * ⟪ray, bend vec slope⟫_ℝ ^ 2 at estimate
    rwa [radialComponent, neg_sq, ← rayRead, inner_gradient_left] at estimate

end Cartan.Proof
