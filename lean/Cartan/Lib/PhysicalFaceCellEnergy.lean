import Cartan.Lib.PhysicalFaceCoefficients
import Cartan.Lib.PhysicalFaceMoments
import Cartan.Lib.FaceMomentGradient
import Cartan.Lib.FacePotentialEstimate

noncomputable section

open Set Matrix MeasureTheory
open scoped Matrix

namespace Cartan.PhysicalFaceCellEnergy

open PhysicalChamberForms PhysicalFaceCoordinates FaceBoxAverages PhysicalFaceMoments PhysicalFaceCoefficients

variable {dim : ℕ} {center : PhysicalCenter} {alpha shift : ℝ}

def height (cell : Cell (.physical dim)) (test : tests) : bounded := ofContinuous (pull_smooth cell test).continuous

def gradient (cell : Cell (.physical dim)) (test : tests) (axis : Fin 2) : bounded :=
  ofContinuous (partial_continuous (pull_smooth cell test) axis)

def shape (cell : Cell (.physical dim)) (face : Fin 4) : bounded := ofContinuous (field := (cell.shape face).uncurry) (by
  change Continuous (fun pair : Point => cell.shape face pair.1 pair.2)
  by_cases present : cell.present face = true
  · have cases' : face = 0 ∨ face = 1 ∨ face = 2 ∨ face = 3 := by fin_cases face <;> decide
    rcases cases' with rfl | rfl | rfl | rfl <;> simp [Cell.shape, present] <;> fun_prop
  · simp [Cell.shape, present, continuous_const])

abbrev localField (center : PhysicalCenter) (alpha shift : ℝ) (cell : Cell (.physical dim)) (pair : Point) :=
  physicalCellForm dim center alpha shift cell pair.1 pair.2

def principalEnergy (center : PhysicalCenter) (alpha shift : ℝ) (cell : Cell (.physical dim))
    (test : tests) (pair : Point) := quadratic (localField center alpha shift cell pair).principal
      (fun axis => (gradient cell test axis).val pair)

def physicalPot (regular : ChamberBounds dim center) (cell : Cell (.physical dim)) (bounds : LocalBounds)
    (valid : bounds.valid cell (physicalCellForm dim center alpha shift cell)) : bounded :=
  ⟨fun pair => (localField center alpha shift cell pair).potential, potential_regular regular cell alpha shift bounds valid⟩

def comparisonPot (regular : ChamberBounds dim center) (cell : Cell (.physical dim)) (bounds : LocalBounds)
    (valid : bounds.valid cell (physicalCellForm dim center alpha shift cell)) : bounded :=
  if bounds.useUpper then constant bounds.upperPot else physicalPot regular cell bounds valid

theorem comparisonPot_apply (regular : ChamberBounds dim center) (cell : Cell (.physical dim)) (bounds : LocalBounds)
    (valid : bounds.valid cell (physicalCellForm dim center alpha shift cell)) (pair : Point) :
    (comparisonPot regular cell bounds valid).val pair = bounds.pot (physicalCellForm dim center alpha shift cell) pair.1 pair.2 := by
  cases h : bounds.useUpper <;> simp [comparisonPot, LocalBounds.pot, h] <;> rfl

theorem principal_integral (regular : ChamberBounds dim center) (cell : Cell (.physical dim)) (bounds : LocalBounds)
    (valid : bounds.valid cell (physicalCellForm dim center alpha shift cell)) (test : tests) :
    let energy := principalEnergy center alpha shift cell test
    IntegrableOn (fun pair => (weight cell).val pair * energy pair) box ∧
      cellEnergy center alpha shift cell test = squareIntegral cell.weight *
        (raw cell energy - expect cell (physicalPot regular cell bounds valid * (height cell test)^2)) := by
  let energy := principalEnergy center alpha shift cell test
  let loss : bounded := physicalPot regular cell bounds valid * (height cell test)^2
  let original (pair : Point) := (localField center alpha shift cell pair).eval
    (fun axis => (gradient cell test axis).val pair) ((height cell test).val pair)
  let total (pair : Point) := density (dim := dim) center alpha shift test (point cell pair.1 pair.2) *
    jac (2/3) 128 cell.col pair.2 * jac 2 512 cell.row pair.1
  have ht : Continuous total := (((density_continuous regular alpha shift test).comp
    (((coord_continuous ..).comp continuous_fst).prodMk ((coord_continuous ..).comp continuous_snd))).mul
    ((jac_continuous _ (by decide : 0 < 128) _).comp continuous_snd)).mul
    ((jac_continuous _ (by decide : 0 < 512) _).comp continuous_fst)
  have hint : IntegrableOn (fun pair => (weight cell).val pair * original pair) box :=
    (integrableOn_congr_fun (g := total) (fun _ inside => weighted_cell_eval center alpha shift cell test inside)
      measurable_box).mpr (integrable (ofContinuous ht))
  have hl := integrable (weight cell * loss)
  have separate : (fun pair => (weight cell).val pair * energy pair) =
      fun pair => (weight cell).val pair * original pair + (weight cell).val pair * loss.val pair := by
    funext pair
    dsimp only [energy, principalEnergy, original, Form.eval, localField]
    rw [physicalCellForm_linear]
    change _ = (weight cell).val pair * (_ + 2 * (height cell test).val pair * (0 ⬝ᵥ _) -
        (localField center alpha shift cell pair).potential * (height cell test).val pair ^ 2) +
      (weight cell).val pair * ((localField center alpha shift cell pair).potential * (height cell test).val pair^2)
    rw [zero_dotProduct]
    ring
  refine ⟨separate ▸ hint.add hl, ?_⟩
  change squareIntegral (fun time angle => (weight cell).val (time, angle) * original (time, angle)) =
    squareIntegral cell.weight * (raw cell energy - raw cell loss.val)
  rw [square_eq hint]
  unfold raw
  rw [separate, integral_add (f := fun pair => (weight cell).val pair * original pair)
    (g := fun pair => (weight cell).val pair * loss.val pair) hint hl]
  field_simp [(mass_pos cell).ne']
  ring

theorem variance_energy (regular : ChamberBounds dim center) (cell : Cell (.physical dim)) (bounds : LocalBounds)
    (valid : bounds.valid cell (physicalCellForm dim center alpha shift cell)) (test : tests) :
    let value := height cell test
    expect cell ((value - constant (expect cell value))^2) ≤
      bounds.variance * raw cell (principalEnergy center alpha shift cell test) := by
  let value := height cell test
  let energy := principalEnergy center alpha shift cell test
  let squared : bounded := ((2 : ℝ)⁻¹) • ((gradient cell test 0)^2 + (gradient cell test 1)^2)
  have half : expect cell ((value - constant (expect cell value))^2) ≤ expect cell squared := by
    dsimp only [squared]
    rw [map_smul, smul_eq_mul, map_add]
    simp only [expect_eq]
    change cell.average (fun t a => (pull cell test t a - cell.average (pull cell test))^2) ≤
      (2 : ℝ)⁻¹ * (cell.average (fun t a => (derivAxis 0 (pull cell test) t a)^2) +
      cell.average (fun t a => (derivAxis 1 (pull cell test) t a)^2))
    simpa only [div_eq_inv_mul] using pull_variance cell test
  have hint := (principal_integral regular cell bounds valid test).1
  have pointwise (pair : Point) (inside : pair ∈ box) : squared.val pair ≤ bounds.variance * energy pair := by
    obtain ⟨pd, _, _, bound⟩ := valid.1 pair.1 pair.2 inside
    have hv := valid.2.2.2.1
    have basic := FaceMomentGradient.coercivity pd hv (by simpa using bound)
      (fun axis => (gradient cell test axis).val pair)
    change (2 : ℝ)⁻¹ * (((gradient cell test 0).val pair)^2 + ((gradient cell test 1).val pair)^2) ≤
      bounds.variance * quadratic (localField center alpha shift cell pair).principal (fun axis => (gradient cell test axis).val pair)
    simpa only [div_eq_inv_mul] using basic
  have int_mul := hint.const_mul bounds.variance
  have maineq : (fun pair => (weight cell).val pair * (bounds.variance * energy pair)) =
      fun pair => bounds.variance * ((weight cell).val pair * energy pair) := by funext pair; ring
  have result := raw_le cell (integrable (weight cell * squared)) (maineq ▸ int_mul) pointwise
  apply half.trans
  change raw cell squared.val ≤ bounds.variance * ((∫ pair in box, (weight cell).val pair * energy pair) / _)
  convert result using 1
  unfold raw
  rw [maineq, integral_const_mul]
  ring

end Cartan.PhysicalFaceCellEnergy
