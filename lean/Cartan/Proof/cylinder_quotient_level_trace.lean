import Cartan.Spec.cylinder_quotient_level_trace
import Cartan.Lib.CylinderLevelGradientCoordinates
import Cartan.Lib.RoundConstraintJets
import Cartan.Lib.RoundCodimensionTwoTrace

noncomputable section

open Set Cartan.Round Cartan.Cylinder
open scoped InnerProductSpace ContDiff Matrix

namespace Cartan.Proof

theorem cylinder_quotient_level_trace : Cartan.Spec.cylinder_quotient_level_trace := by
  classical
  intro domain equation opened smoothEquation point atLevel regular patch atPatch
  refine ⟨?_, productGradient_axial equation point⟩
  rcases atPatch with ⟨rfl, patchDomain, mem, openPatch, smoothChart, injective, _, neighborhood, _, imageEq⟩
  let point := patch.chart patch.base
  let tangent := first patch.chart patch.base
  let radial := appendReal (horizontal point) 0
  let gradientVec := productGradient equation point
  let normal := ‖gradientVec‖⁻¹ • gradientVec
  have level (param) (hp : param ∈ patchDomain) : patch.chart param ∈ levels domain equation := by
    have inside : patch.chart param ∈ patch.chart '' patchDomain := ⟨param, hp, rfl⟩
    rw [imageEq] at inside
    exact inside.1
  have unit : ‖horizontal point‖ = 1 := atLevel.2.2.1
  have smoothPoint : ContDiffAt ℝ ∞ equation point := smoothEquation.contDiffAt (opened.mem_nhds atLevel.1)
  have levelJets := chart_level_jets (base := patch.base) openPatch mem smoothChart
    (fun param hp => smoothEquation.contDiffAt (opened.mem_nhds (level param hp).1))
    (fun param hp => (level param hp).2.2.2)
  have unitJets := chart_unit_jets horizontalMap openPatch mem smoothChart (fun param hp => (level param hp).2.2.1)
  have tangentAngle (idx) : ⟪horizontal (tangent idx), horizontal point⟫_ℝ = 0 := unitJets.1 idx
  have indep : LinearIndependent ℝ tangent := by
    change LinearIndependent ℝ (fun idx => (fderiv ℝ patch.chart patch.base) (EuclideanSpace.single idx 1))
    simpa only [Function.comp_def, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, ContinuousLinearMap.coe_coe] using
      (EuclideanSpace.basisFun (Fin 5) ℝ).toBasis.linearIndependent.map'
        (fderiv ℝ patch.chart patch.base).toLinearMap (LinearMap.ker_eq_bot_of_injective (injective _ mem))
  have rr : ⟪radial, radial⟫_ℝ = 1 := by
    rw [inner_append_zero, horizontal_append_zero, real_inner_self_eq_norm_sq, unit, one_pow]
  have nn : ⟪normal, normal⟫_ℝ = 1 := by
    have nz : ‖gradientVec‖ ≠ 0 := norm_ne_zero_iff.mpr regular
    simp [normal, norm_smul, nz]
  have rn : ⟪radial, normal⟫_ℝ = 0 := by
    dsimp only [normal, gradientVec]
    rw [real_inner_smul_right, productGradient_pair, horizontal_append_zero, real_inner_self_eq_norm_sq, unit]
    ring
  have tr (idx) : ⟪tangent idx, radial⟫_ℝ = 0 := (inner_append_zero ..).trans (tangentAngle idx)
  have tn (idx) : ⟪tangent idx, normal⟫_ℝ = 0 := by
    dsimp only [normal, gradientVec]
    rw [real_inner_smul_right, productGradient_pair, levelJets.1 idx, tangentAngle idx]
    ring
  let form : LinearMap.BilinForm ℝ (Space 7) := (fderiv ℝ (fderiv ℝ equation) point).toLinearMap₁₂ -
    fderiv ℝ equation point radial • (innerₗ (Space 6)).compl₁₂ horizontalMap.toLinearMap horizontalMap.toLinearMap
  have form_apply (left right) : form left right = fderiv ℝ (fderiv ℝ equation) point left right -
      fderiv ℝ equation point radial * ⟪horizontal left, horizontal right⟫_ℝ := rfl
  have entries (row col) : secondForm patch.chart patch.base gradientVec row col = -form (tangent row) (tangent col) := by
    change ⟪second patch.chart patch.base row col, productGradient equation point⟫_ℝ = _
    rw [productGradient_pair, form_apply]
    have sphereEntry : ⟪horizontal (second patch.chart patch.base row col), horizontal point⟫_ℝ +
        ⟪horizontal (tangent row), horizontal (tangent col)⟫_ℝ = 0 := by
      rw [real_inner_comm (horizontal (tangent col)) (horizontal (tangent row))]
      exact unitJets.2 row col
    have fieldEntry : fderiv ℝ equation point (second patch.chart patch.base row col) +
        fderiv ℝ (fderiv ℝ equation) point (tangent row) (tangent col) = 0 := levelJets.2 row col
    change _ - fderiv ℝ equation point radial * _ = _
    linear_combination fieldEntry - fderiv ℝ equation point radial * sphereEntry
  have frame := codimensionTwo_frame_trace tangent radial normal form indep rr nn rn tr tn
  have traceEq : levelTrace equation point =
      ∑ row, ∑ col, (Matrix.gram ℝ tangent)⁻¹ row col * form (tangent col) (tangent row) := by
    rw [← frame]
    unfold levelTrace
    apply Finset.sum_congr rfl
    intro idx _
    dsimp only
    rw [form_apply, fixed_direction_hessian smoothPoint, real_inner_self_eq_norm_sq]
  change mean patch.chart patch.base gradientVec = -levelTrace equation point
  rw [traceEq]
  simp only [mean, shape, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, entries, mul_neg, Finset.sum_neg_distrib]
  rfl

end Cartan.Proof
