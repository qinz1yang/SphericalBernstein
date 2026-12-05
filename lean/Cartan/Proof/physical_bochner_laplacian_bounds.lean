import Cartan.Spec.physical_bochner_laplacian_bounds
import Cartan.Lib.ChordHeatAreaCalculus
import Cartan.Lib.RoundSurfaceBridge
import Cartan.Lib.SphereCurveTangentTrace
import Cartan.Lib.OrthogonalHyperplaneHessianTrace
import Cartan.Lib.GaugeLaplacianRowEstimate

noncomputable section

open Set
open scoped InnerProductSpace
open Cartan.EuclidVar.Analysis.GeometricMeasure.Submanifold
open Cartan.PhysicalChordGauge Cartan.PhysicalDistanceBochnerForms

namespace Cartan.Proof

theorem physical_bochner_laplacian_bounds : Cartan.Spec.physical_bochner_laplacian_bounds := by
  intro dim center normal height distance row tube gate
  dsimp only
  intro charts coordinate leaf graphTrace energy point member
  let surface := graphSet dim center normal height
  let sphere : Set (Vec (dim + 6)) := Metric.sphere 0 1
  have inside : surface ⊆ sphere := by
    rintro _ ⟨pos, _, rfl⟩
    exact pos.property
  have foot : ∃ base ∈ Round.inSpace (PhysicalSignedTube.surface dim center),
      Round.normalPoint base (normal base) (height base) = point := by
    obtain ⟨pos, hpos, rfl⟩ := member
    exact hpos
  obtain ⟨base, baseMem, atPoint⟩ := foot
  let ray := Round.normalDirection base (normal base) (height base)
  let centerMean := centerTrace dim center normal base
  let coeff := ((dim + 4 : ℕ) : ℝ) + shapeCap dim ^ 2
  let slope := ‖tangentialGradient surface distance point‖
  let hess := fderiv ℝ (fderiv ℝ distance) point
  have short : |height base| ≤ 1 / 320000 := by linarith only [gate.1 base baseMem]
  have tubeData : distance point = height base ∧ gradient distance point = ray := by
    simpa only [atPoint] using coordinate.2 base baseMem (height base) (lt_of_le_of_lt short (by norm_num))
  have rayFrame : ‖ray‖ = 1 ∧ ⟪point, ray⟫_ℝ = 0 := by
    obtain ⟨unit, perp⟩ := tube.unit base baseMem
    simpa only [atPoint] using TransverseRayEstimates.frame_inner (RoundVar.norm_of_mem_inSpace baseMem) unit perp (height base)
  let tangent := tangentSpaceT surface point
  let plane := tangentSpaceT sphere point
  have unitPoint : ‖point‖ = 1 := mem_sphere_zero_iff_norm.mp (inside member)
  have planeEq : plane = (ℝ ∙ point)ᗮ := SphereCurveTangentTrace.tangent_sphere unitPoint
  have nested : tangent ≤ plane := planeEq.symm ▸ SphereCurveTangentTrace.tangent_le_radial_orthogonal inside
  have rayMem : ray ∈ plane := planeEq.symm ▸ Submodule.mem_orthogonal_singleton_iff_inner_right.mpr rayFrame.2
  have tangentRank : Module.finrank ℝ tangent = 2 * halfDim dim := ChordHeatAreaCalculus.tangent_rank charts member
  have codim : Module.finrank ℝ plane = Module.finrank ℝ tangent + 1 := by
    have : Fact (Module.finrank ℝ (Vec (dim + 6)) = (dim + 5) + 1) := ⟨by simp⟩
    have nonzero : point ≠ 0 := norm_ne_zero_iff.mp (by rw [unitPoint]; norm_num)
    rw [planeEq, Submodule.finrank_orthogonal_span_singleton (n := dim + 5) nonzero, tangentRank]
    rcases row with rfl | rfl <;> decide
  obtain ⟨tilted, tiltedMem, _, traceEq, tiltSq⟩ :=
    OrthogonalHyperplaneHessianTrace.exists_normal_trace_tilt nested codim hess rayMem rayFrame.1
  have tiltedPerp : ⟪point, tilted⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (planeEq ▸ tiltedMem)
  have slopeEq : slope = ‖tangent.starProjection ray‖ := by
    dsimp only [slope, tangentialGradient, tangentProjectionT, tangent]
    rw [tubeData.2]
  have leafInfo := (leaf base baseMem).2 (height base) short
  dsimp only at leafInfo
  rw [atPoint] at leafInfo
  have parallel : |testLaplacian sphere distance point + centerMean| ≤ coeff * |height base| := leafInfo.1
  have tiltBound : |hess tilted tilted| ≤ shapeCap dim * slope ^ 2 := by
    have bound := leafInfo.2 tilted tilted tiltedPerp tiltedPerp
    change |hess tilted tilted| ≤ shapeCap dim * ‖tilted - ⟪ray, tilted⟫_ℝ • ray‖ * ‖tilted - ⟪ray, tilted⟫_ℝ • ray‖ at bound
    rwa [mul_assoc, ← sq, tiltSq, ← slopeEq] at bound
  have signed : |⟪meanCurvatureT surface point, ray⟫_ℝ - centerMean| ≤ traceCap dim := by
    simpa only [atPoint] using graphTrace.rayTrace base baseMem
  have sphereMean : fderiv ℝ distance point (meanCurvatureT sphere point) = 0 := by
    rw [← inner_gradient_left, tubeData.2, real_inner_comm]
    exact SphereCurveTangentTrace.mean_pair_tangent rayMem
  have graphMean : fderiv ℝ distance point (meanCurvatureT surface point) = ⟪meanCurvatureT surface point, ray⟫_ℝ := by
    rw [← inner_gradient_left, tubeData.2, real_inner_comm]
  have lapEq : testLaplacian surface distance point =
      (testLaplacian sphere distance point + centerMean) + (⟪meanCurvatureT surface point, ray⟫_ℝ - centerMean) -
        hess tilted tilted := by
    change (∑ index, hess (tangentFrameT sphere point index) (tangentFrameT sphere point index)) =
      (∑ index, hess (tangentFrameT surface point index) (tangentFrameT surface point index)) + hess tilted tilted at traceEq
    unfold testLaplacian
    simp only [sphereMean, graphMean, ← show fderiv ℝ (fderiv ℝ distance) point = hess from rfl] at traceEq ⊢
    linarith only [traceEq]
  have estimate : |testLaplacian surface distance point| ≤ coeff * |height base| + traceCap dim + shapeCap dim * slope ^ 2 := by
    rw [lapEq]
    exact (abs_sub ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add parallel signed)) tiltBound)
  have slopeNonneg : 0 ≤ slope := norm_nonneg _
  have slopeBound : slope ≤ 1 / 2000 := by
    have localEnergy := energy point member
    change slope ^ 2 + (160 * distance point) ^ 2 ≤ (1 / 2000 : ℝ) ^ 2 at localEnergy
    exact (sq_le_sq₀ slopeNonneg (by norm_num)).mp (by linarith only [localEnergy, sq_nonneg (160 * distance point)])
  let ceiling : ℝ := if dim = 4 then 29 else 35 / 4
  have constants : 0 ≤ shapeCap dim ∧ 0 ≤ ceiling ∧ (coeff / 160) ^ 2 + 1 ≤ ceiling ^ 2 ∧
      ceiling + 2 * shapeCap dim * (1 / 2000) ≤ drift dim := by
    rcases row with rfl | rfl <;> norm_num [shapeCap, ceiling, coeff, drift]
  have bounds := GaugeLaplacianRowEstimate.bounds (scaled := 160 * |height base|) (trace := traceCap dim)
    slopeNonneg slopeBound constants.1 constants.2.1 constants.2.2.1 constants.2.2.2
    (show |testLaplacian surface distance point| ≤ coeff / 160 * (160 * |height base|) + traceCap dim + shapeCap dim * slope ^ 2 by
      linarith only [estimate])
  change |testLaplacian surface distance point| ≤ drift dim * Real.sqrt (slope ^ 2 + (160 * distance point) ^ 2 + traceCap dim ^ 2) ∧
    2 * |testLaplacian surface distance point| * slope ≤ drift dim * (slope ^ 2 + (160 * distance point) ^ 2 + traceCap dim ^ 2)
  simpa only [tubeData.1, mul_pow, sq_abs] using bounds

end Cartan.Proof
