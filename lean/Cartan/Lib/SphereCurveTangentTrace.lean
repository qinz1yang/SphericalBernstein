import Cartan.Lib.EuclidVarDivergence
import Cartan.Lib.TransverseRayEstimates
import Mathlib.Analysis.Normed.Module.Normalize

noncomputable section

open Set Filter Topology
open scoped InnerProductSpace
open Cartan.EuclidVar.Analysis.GeometricMeasure.Submanifold

namespace Cartan.SphereCurveTangentTrace

variable {amb : ℕ} {surface : Set (Vec amb)} {point : Vec amb}

theorem tangent_le_radial_orthogonal (inside : surface ⊆ Metric.sphere 0 1) :
    tangentSpaceT surface point ≤ (ℝ ∙ point)ᗮ := by
  apply Submodule.span_le.mpr
  rintro speed ⟨curve, _, maps, start, derivative⟩
  apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
  have constant : (fun time => ⟪curve time, curve time⟫_ℝ) =ᶠ[𝓝 0] fun _ => 1 := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with time interval
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp (inside (maps interval)), one_pow]
  have zero := ((derivative.inner ℝ derivative).congr_of_eventuallyEq constant.symm).unique
    (hasDerivAt_const (0 : ℝ) 1)
  rw [start, real_inner_comm speed point] at zero
  linarith [real_inner_comm point speed]

theorem tangent_sphere (unit : ‖point‖ = 1) :
    tangentSpaceT (Metric.sphere 0 1) point = (ℝ ∙ point)ᗮ := by
  refine le_antisymm (tangent_le_radial_orthogonal Subset.rfl) ?_
  intro vec perpendicular
  by_cases zero : vec = 0
  · simp [zero]
  have ortho := Submodule.mem_orthogonal_singleton_iff_inner_right.mp perpendicular
  let direction := NormedSpace.normalize vec
  have unitDir : ‖direction‖ = 1 := NormedSpace.norm_normalize_eq_one_iff.mpr zero
  have perpDir : ⟪point, direction⟫_ℝ = 0 := by simp [direction, NormedSpace.normalize, ortho, real_inner_smul_right]
  have member : direction ∈ tangentSpaceT (Metric.sphere 0 1) point := by
    apply Submodule.subset_span
    refine ⟨Round.normalPoint point direction, ?_, fun time _ => mem_sphere_zero_iff_norm.mpr
      (NormalTube.norm_normalPoint unit unitDir perpDir time), by simp [Round.normalPoint], ?_⟩
    · exact ((Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)).contDiffOn
    · change HasDerivAt (fun time : ℝ => Real.cos time • point + Real.sin time • direction) direction 0
      simpa [Pi.add_def] using! ((Real.hasDerivAt_cos 0).smul_const point).add
        ((Real.hasDerivAt_sin 0).smul_const direction)
  simpa only [direction, NormedSpace.norm_smul_normalize] using
    (tangentSpaceT (Metric.sphere 0 1) point).smul_mem ‖vec‖ member

private theorem second_orthogonal {first second test : Vec amb}
    (firstMem : first ∈ tangentSpaceT surface point) (secondMem : second ∈ tangentSpaceT surface point)
    (testMem : test ∈ tangentSpaceT surface point) :
    ⟪secondFundamentalFormT surface point first second, test⟫_ℝ = 0 := by
  let proj := tangentProjectionT surface
  let jet := fderivWithin ℝ proj surface point
  change ⟪jet first second, test⟫_ℝ = 0
  by_cases diff : DifferentiableWithinAt ℝ proj surface point
  · refine Submodule.span_induction (p := fun vec _ => ⟪jet vec second, test⟫_ℝ = 0)
      ?_ (by simp) (fun _ _ _ _ lhs rhs => by simp [map_add, inner_add_left, lhs, rhs])
      (fun scalar _ _ eqn => by simp [map_smul, real_inner_smul_left, eqn]) firstMem
    rintro speed ⟨curve, _, maps, start, derivative⟩
    have stays : ∀ᶠ time in 𝓝 0, curve time ∈ surface := by
      filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with time ht
      exact maps ht
    have projected : HasDerivAt (proj ∘ curve) (jet speed) 0 :=
      diff.hasFDerivWithinAt.comp_hasDerivAt_of_eq 0 derivative stays start.symm
    have once : HasDerivAt (fun time => proj (curve time) second) (jet speed second) 0 := by
      simpa using projected.clm_apply (hasDerivAt_const 0 second)
    have twice := projected.clm_apply once
    have same : (fun time => proj (curve time) (proj (curve time) second)) = fun time => proj (curve time) second := by
      funext time
      exact Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem ..)
    have eqn := (twice.congr_of_eventuallyEq (Filter.EventuallyEq.symm (Filter.Eventually.of_forall (congrFun same)))).unique once
    have fixed : proj point second = second := Submodule.starProjection_eq_self_iff.mpr secondMem
    change jet speed (proj (curve 0) second) + proj (curve 0) (jet speed second) = jet speed second at eqn
    rw [start, fixed, add_eq_left] at eqn
    have perpendicular := (tangentSpaceT surface point).starProjection_inner_eq_zero (jet speed second) test testMem
    change ⟪jet speed second - proj point (jet speed second), test⟫_ℝ = 0 at perpendicular
    simpa only [eqn, sub_zero] using perpendicular
  · simp [jet, fderivWithin_zero_of_not_differentiableWithinAt diff]

theorem mean_pair_tangent {test : Vec amb} (member : test ∈ tangentSpaceT surface point) :
    ⟪meanCurvatureT surface point, test⟫_ℝ = 0 := by
  rw [meanCurvatureT, sum_inner]
  exact Finset.sum_eq_zero fun index _ => second_orthogonal
    ((stdOrthonormalBasis ℝ (tangentSpaceT surface point) index).property)
    ((stdOrthonormalBasis ℝ (tangentSpaceT surface point) index).property) member

end Cartan.SphereCurveTangentTrace
