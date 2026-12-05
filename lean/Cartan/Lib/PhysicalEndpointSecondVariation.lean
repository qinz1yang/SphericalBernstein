import Cartan.Lib.PhysicalChamberEndpointEstimate
import Cartan.Lib.PhysicalParallelGateEstimates

noncomputable section

open Set MeasureTheory

namespace Cartan.PhysicalEndpointSecondVariation

open PhysicalDistanceHomotopy PhysicalChamberForms PhysicalTrialQuadrature PhysicalSignedChamberIndex
open PhysicalChamberEndpointEstimate PhysicalDistanceMassForms

variable {dim : ℕ} [NeZero dim] {center : PhysicalCenter} {normal : Vec (dim + 6) → Vec (dim + 6)}
  (tube : PhysicalSignedTube.SignedTube dim center normal) (model : FiberModel dim)

include tube

def fieldJetMap (point : ℝ × ℝ) (member : point ∈ chamber) : Fields dim center →ₗ[ℝ] Jet (dim + 4) where
  toFun field := fieldJet model field point
  map_add' := by
    intro left right
    refine Prod.ext rfl ?_
    change model.liftSlope point.1 point.2 (jet (left + right).val point) = _ + _
    dsimp only [fieldJet]
    rw [← map_add]
    congr 1
    ext axis
    change jet (left.val + right.val) point axis = _
    simp only [jet_eq ((field_differentiable tube left member).add (field_differentiable tube right member)),
      jet_eq (field_differentiable tube left member), jet_eq (field_differentiable tube right member), Pi.add_apply,
      fderiv_add (field_differentiable tube left member) (field_differentiable tube right member), add_apply]
  map_smul' := by
    intro scale field
    refine Prod.ext rfl ?_
    change model.liftSlope point.1 point.2 (jet (scale • field).val point) = scale • _
    dsimp only [fieldJet]
    rw [← map_smul]
    congr 1
    ext axis
    simp only [SetLike.val_smul, jet, derivAxis, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> rw [deriv_const_mul_field]

private def formAt (height : SignedHeight dim center) (point : ℝ × ℝ) (member : point ∈ chamber) :
    LinearMap.BilinForm ℝ (Fields dim center) :=
  let data := fieldJetMap tube model point member
  let base := model.jet center height.val point.1 point.2
  let second := fderiv ℝ (fderiv ℝ (areaRatio (model.curv point.1 point.2))) base
  (geometry dim center point.1 point.2).density •
    (((ContinuousLinearMap.coeLM ℝ).comp second.toLinearMap).compl₁₂ data data)

private theorem formAt_apply (height : SignedHeight dim center) (point : ℝ × ℝ) (member : point ∈ chamber)
    (left right : Fields dim center) :
    formAt tube model height point member left right = fiberHessian model height left right point := by
  rw [fiberHessian, iteratedFDeriv_two_apply]
  rfl

def integralForm (height : SignedHeight dim center)
    (integrable : ∀ left right, Integrable (fiberHessian model height left right) rectangle) :
    LinearMap.BilinForm ℝ (Fields dim center) :=
  LinearMap.mk₂ ℝ (fun left right => PhysicalTrialQuadrature.integral (fiberHessian model height left right))
    (by
      intro first second right
      unfold PhysicalTrialQuadrature.integral
      rw [← integral_add (integrable first right) (integrable second right)]
      apply integral_congr_ae
      filter_upwards [ae_interior] with point member
      simp only [← formAt_apply tube model height point member, map_add, LinearMap.add_apply])
    (by
      intro scale left right
      unfold PhysicalTrialQuadrature.integral
      rw [← integral_smul]
      apply integral_congr_ae
      filter_upwards [ae_interior] with point member
      simp only [← formAt_apply tube model height point member, map_smul, LinearMap.smul_apply])
    (by
      intro left first second
      unfold PhysicalTrialQuadrature.integral
      rw [← integral_add (integrable left first) (integrable left second)]
      apply integral_congr_ae
      filter_upwards [ae_interior] with point member
      simp only [← formAt_apply tube model height point member, map_add])
    (by
      intro scale left right
      unfold PhysicalTrialQuadrature.integral
      rw [← integral_smul]
      apply integral_congr_ae
      filter_upwards [ae_interior] with point member
      simp only [← formAt_apply tube model height point member, map_smul])

theorem integralForm_symmetric (bounds : ChamberBounds dim center) (agrees : ModelAgrees model center)
    (height : SignedHeight dim center) (gate : Gate dim center height.val (1 / 2000))
    (hi : ∀ left right, Integrable (fiberHessian model height left right) rectangle) :
    (integralForm tube model height hi).IsSymm := by
  constructor
  intro left right
  apply integral_congr_ae
  filter_upwards [ae_interior] with point member
  obtain ⟨pot, _, _, _⟩ := agrees _ _ member
  have upper : fiberPotential (model.curv point.1 point.2) ≤ 4393 := pot.le.trans
    ((bounds.curvature _ _ member).2.1.trans (by split <;> norm_num))
  have hb : point.1 ∈ Icc 0 (Real.pi / 2) := Ioo_subset_Icc_self member.1
  have hl : point.2 ∈ Icc (-(Real.pi / 6)) (Real.pi / 6) := ⟨by linarith [member.2.1, Real.pi_pos], member.2.2.le⟩
  have short : |(model.jet center height.val point.1 point.2).1| ≤ 1 / 320000 := by
    change |height.val (Polar.sectionPoint dim (physicalPoint center point.1 point.2))| ≤ _
    linarith only [gate.1 _ (PhysicalHeightSection.section_mem tube hb hl)]
  have symm := (PhysicalParallelGateEstimates.short_area_smooth upper short).isSymmSndFDerivAt (by simp)
  simp only [fiberHessian, iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [symm.eq (fieldJet model left point) (fieldJet model right point)]

theorem kernel_of_fiber_second_variation (dim_ge : 2 ≤ dim) (bounds : ChamberBounds dim center)
    (agrees : ModelAgrees model center) (est : HasFiberEstimates (dim + 4))
    (height : SignedHeight dim center) (gate : Gate dim center height.val (1 / 2000)) {count : ℕ}
    (cap : Spectral.IndexAtMost (form dim center (65 / 63) 0) count)
    (trial : Spectral.HasNegativePlane (form dim center (63 / 65) 0) count)
    (realized : ∀ test : tests, test.val ∈ Fields dim center)
    (hi : ∀ left right, Integrable (fiberHessian model height left right) rectangle)
    (variation : ∀ direction test : SignedHeight dim center, HasDerivAt
      (fun step : ℝ => firstArea dim center (height.val + step • direction.val) test.val)
      (calibration dim * PhysicalTrialQuadrature.integral
        (fiberHessian model height (restrict dim center direction) (restrict dim center test))) 0) :
    TrivialKernel dim center height.val :=
  PhysicalChamberEndpointKernel.trivialKernel_of_endpoint_estimate tube bounds dim_ge cap trial realized
    (integralForm tube model height hi) (integralForm_symmetric tube model bounds agrees height gate hi) variation
    (fun field hne => integrated_error dim_ge tube bounds model agrees est height gate field hne (hi field field))

end Cartan.PhysicalEndpointSecondVariation
