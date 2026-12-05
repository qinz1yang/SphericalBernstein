import Cartan.Lib.PhysicalDistanceMassForms
import Cartan.Lib.PhysicalChamberJets
import Cartan.Lib.PhysicalGraphPlacement
import Cartan.Lib.AngularFrameArea

noncomputable section

open Matrix
open scoped InnerProductSpace ContDiff

namespace Cartan.PhysicalDistancePrincipalJetControl

open PhysicalDistanceMassForms PhysicalDistanceHomotopy PhysicalChamberJets PhysicalSectionRealization

theorem gram_dual_bound {size ambient : ℕ} (frame : Fin size → Vec ambient)
    (functional : Vec ambient →L[ℝ] ℝ) :
    quadratic (gram ℝ frame)⁻¹ (fun index => functional (frame index)) ≤ ‖functional‖ ^ 2 := by
  classical
  by_cases unit : IsUnit (gram ℝ frame).det
  · let slope := fun index => functional (frame index)
    let coeff := (gram ℝ frame)⁻¹ *ᵥ slope
    let tangent := Angular.synth frame coeff
    have pairEq : Angular.pairings frame tangent = slope := by
      rw [Angular.pairings_synth, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ unit, Matrix.one_mulVec]
    have square : ‖tangent‖ ^ 2 = quadratic (gram ℝ frame)⁻¹ slope := calc
      ‖tangent‖ ^ 2 = ⟪Angular.synth frame coeff, tangent⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
      _ = coeff ⬝ᵥ slope := by rw [Angular.synth_inner, pairEq]
      _ = _ := dotProduct_comm _ _
    have realize : functional tangent = quadratic (gram ℝ frame)⁻¹ slope := calc
      functional tangent = coeff ⬝ᵥ slope := by simp [tangent, Angular.synth, slope, dotProduct]
      _ = _ := dotProduct_comm _ _
    have estimate := functional.le_opNorm tangent
    rw [Real.norm_eq_abs, realize, ← square, abs_of_nonneg (sq_nonneg _)] at estimate
    change quadratic (gram ℝ frame)⁻¹ slope ≤ _
    rw [← square]
    nlinarith only [estimate, sq_nonneg (‖functional‖ - ‖tangent‖)]
  · rw [Matrix.nonsing_inv_apply_not_isUnit _ unit]
    simp [quadratic]

variable {dim : ℕ} [NeZero dim] {center : PhysicalCenter} {normal : Vec (dim + 6) → Vec (dim + 6)}
  {beta label : ℝ}

private abbrev embedding (dim : ℕ) [NeZero dim] :=
  PhysicalGraphPlacement.meridian (sectionAxis dim) (sectionAxis_unit dim)

private theorem section_jet_apply (tube : PhysicalSignedTube.SignedTube dim center normal)
    (member : interior beta label) {field : Height dim} (regular : ContDiff ℝ 2 field) (index : Fin 2) :
    sectionJet dim center field beta label index =
      fderiv ℝ field (Polar.sectionPoint dim (physicalPoint center beta label))
        (embedding dim (derivAxis index (physicalPoint center) beta label)) := by
  let site := (beta, label)
  let points := Function.uncurry (physicalPoint center)
  have posDiff := (section_contDiffAt (pair := site) tube member).differentiableAt (by decide)
  have derivative := (regular.differentiable (by decide) (embedding dim (points site))).hasFDerivAt.comp site
    ((embedding dim).toContinuousLinearMap.hasFDerivAt.comp site posDiff.hasFDerivAt)
  have identity : field ∘ (embedding dim).toContinuousLinearMap ∘ points =
      Function.uncurry (sectionHeight dim center field) := by
    funext pair
    exact congrArg field (meridian_eq_section dim _)
  rw [identity] at derivative
  change derivAxis index (sectionHeight dim center field) site.1 site.2 = _
  rw [axis_eq_fderiv derivative.differentiableAt, derivative.fderiv,
    axis_eq_fderiv (pair := site) posDiff]
  change fderiv ℝ field (Folded.meridianPoint (sectionAxis dim) (points site)) _ = _
  rw [meridian_eq_section]
  rfl

theorem slope_norm_le (tube : PhysicalSignedTube.SignedTube dim center normal)
    {model : FiberModel dim} (agree : ModelAgrees model center) (member : interior beta label)
    {field : Height dim} (regular : ContDiff ℝ 2 field) :
    ‖(model.jet center field beta label).2‖ ≤
      ‖fderiv ℝ field (Polar.sectionPoint dim (physicalPoint center beta label))‖ := by
  let ambient := fderiv ℝ field (Polar.sectionPoint dim (physicalPoint center beta label))
  let functional := ambient.comp (embedding dim).toContinuousLinearMap
  let frame := fun index => derivAxis index (physicalPoint center) beta label
  have functionalBound : ‖functional‖ ≤ ‖ambient‖ := by
    apply functional.opNorm_le_bound (norm_nonneg _)
    intro point
    change ‖ambient (embedding dim point)‖ ≤ ‖ambient‖ * ‖point‖
    simpa only [LinearIsometry.norm_map] using ambient.le_opNorm (embedding dim point)
  have evaluated : sectionJet dim center field beta label = fun index => functional (frame index) :=
    funext (section_jet_apply tube member regular)
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  calc
    _ = quadratic (gram ℝ frame)⁻¹ (sectionJet dim center field beta label) :=
      (agree beta label member).2.2.1 _
    _ ≤ ‖functional‖ ^ 2 := by rw [evaluated]; exact gram_dual_bound frame functional
    _ ≤ _ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr functionalBound

theorem jet_add (tube : PhysicalSignedTube.SignedTube dim center normal) (member : interior beta label)
    (model : FiberModel dim) {field change : Height dim} (baseReg : ContDiff ℝ 2 field)
    (changeReg : ContDiff ℝ 2 change) :
    model.jet center (field + change) beta label =
      model.jet center field beta label + model.jet center change beta label := by
  apply Prod.ext
  · rfl
  · change model.liftSlope beta label _ = model.liftSlope beta label _ + model.liftSlope beta label _
    rw [← map_add]
    congr 1
    funext index
    rw [Pi.add_apply, section_jet_apply (field := field + change) tube member (baseReg.add changeReg),
      section_jet_apply tube member baseReg, section_jet_apply tube member changeReg,
      fderiv_add (baseReg.differentiable (by decide) _) (changeReg.differentiable (by decide) _)]
    rfl

end Cartan.PhysicalDistancePrincipalJetControl
