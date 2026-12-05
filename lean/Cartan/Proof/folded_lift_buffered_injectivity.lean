import Cartan.Spec.folded_lift_buffered_injectivity
import Cartan.Lib.FoldedBufferSampleRecovery
import Cartan.Lib.CartanOrbitBlocks

noncomputable section

namespace Cartan.Proof

open Folded FoldedOrbitLift FoldedCenterPreparation FoldedBufferRadialRecovery
  FoldedBufferSampleRecovery FoldedGapSpectralRecovery FoldedMeridianUndilation
open scoped Matrix.Norms.Frobenius

private theorem meridianOrbitBlocks {dim : ℕ} (rotation : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (axis : Vec dim) (sample : Vec 4) :
    coordinates dim (act rotation 1 (meridianPoint axis sample)) =
      WithLp.toLp 2 (sample 2 • axis, WithLp.toLp 2 (conjugate rotation (diagonalPart sample), sample 3)) := by
  rw [Polar.coordinates_act, meridianPoint, LinearIsometryEquiv.apply_symm_apply]
  change WithLp.toLp 2 (WithLp.toLp 2 ((1 : Matrix (Fin dim) (Fin dim) ℝ).mulVec
    (sample 2 • axis).ofLp), _) = _
  rw [Matrix.one_mulVec]
  rfl

theorem folded_lift_buffered_injectivity : Cartan.Spec.folded_lift_buffered_injectivity := by
  intro data dim param pos tube rows
  let sectionMap := roundSection data rows
  change SectionBuffer sectionMap → ∀ lift : Sphere (dim + 4) → Sphere (dim + 5),
    IsMeridianLift (dilatedSection param sectionMap) lift → Function.Injective lift
  intro buffer lift graph first second equal
  obtain ⟨beta, betaMem, label, valid, axis, unitAxis, rotation, axial, matrix, target⟩ :=
    (graph first (lift first)).mp rfl
  obtain ⟨otherBeta, otherMem, otherLabel, otherValid, otherAxis, unitOtherAxis, otherRotation,
    otherAxial, otherMatrix, otherTarget⟩ := (graph second (lift first)).mp equal.symm
  let sample := sectionMap beta label
  let otherSample := sectionMap otherBeta otherLabel
  let image := physical param sample
  let otherImage := physical param otherSample
  have unit : ‖sample‖ = 1 := roundSection_unit data rows tube valid
  have otherUnit : ‖otherSample‖ = 1 := roundSection_unit data rows tube otherValid
  have blocks := congrArg (coordinates dim) (target.symm.trans otherTarget)
  rw [meridianOrbitBlocks, meridianOrbitBlocks, physical_eq, physical_eq] at blocks
  have axes : image 2 • axis = otherImage 2 • otherAxis :=
    congrArg (fun parts : Blocks dim => parts.fst) blocks
  have matrices : conjugate rotation (diagonalPart image) = conjugate otherRotation (diagonalPart otherImage) :=
    congrArg (fun parts : Blocks dim => parts.snd.fst) blocks
  have heights : image 3 = otherImage 3 := congrArg (fun parts : Blocks dim => parts.snd.snd) blocks
  obtain ⟨weight, weightPos, axialForm⟩ := physical_axial pos unit
  obtain ⟨otherWeight, otherWeightPos, otherAxialForm⟩ := physical_axial pos otherUnit
  have nonneg : 0 ≤ image 2 := axialForm ▸ mul_nonneg weightPos.le (axial_nonneg buffer betaMem valid)
  have otherNonneg : 0 ≤ otherImage 2 := otherAxialForm ▸ mul_nonneg otherWeightPos.le
    (axial_nonneg buffer otherMem otherValid)
  have axialEq : image 2 = otherImage 2 := by
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg nonneg, abs_of_nonneg otherNonneg,
      unitAxis, unitOtherAxis, mul_one] using congrArg norm axes
  have gaps := physical_gaps buffer pos betaMem valid unit
  have otherGaps := physical_gaps buffer pos otherMem otherValid otherUnit
  have imageEq : image = otherImage := sample_eq_of_orbit (fun index => (gaps index).1)
    (fun index => (otherGaps index).1) axialEq heights matrices
  have sampleEq : sample = otherSample := (recover pos unit).symm.trans
    ((congrArg (fun point => direction (FoldedMeridianUndilation.stretch (√param) point)) imageEq).trans
      (recover pos otherUnit))
  obtain ⟨betaEq, sourceEq⟩ := parameters_of_sample_eq buffer betaMem otherMem valid otherValid unit sampleEq
  have sourceAxes : Real.cos beta • axis = Real.cos otherBeta • otherAxis := by
    rw [← betaEq]
    by_cases zero : image 2 = 0
    · have originalZero : sample 2 = 0 := (mul_eq_zero.mp (axialForm.symm.trans zero)).resolve_left weightPos.ne'
      rw [beta_end_of_axial_zero buffer betaMem valid originalZero, Real.cos_pi_div_two, zero_smul, zero_smul]
    · rw [← axialEq] at axes
      rw [smul_right_injective _ zero axes]
  rw [← imageEq] at matrices
  have sourceMatrices := conjugate_source_eq (fun index => (gaps index).2) matrices
  apply Subtype.ext
  apply (split dim 5).injective
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · exact (axial.trans sourceAxes).trans otherAxial.symm
  · apply frame.injective
    exact matrix.trans (sourceMatrices.trans ((congrArg (fun point => conjugate otherRotation
      (diagonalPart point)) sourceEq).trans otherMatrix.symm))

end Cartan.Proof
