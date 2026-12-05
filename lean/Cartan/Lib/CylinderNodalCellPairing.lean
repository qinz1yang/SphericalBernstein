import Cartan.Lib.CylinderNodalJets
import Cartan.Lib.CylinderNodalIntegration

noncomputable section

open Set MeasureTheory

namespace Cartan.CylinderNodalCellPairing

open CylinderNodalGrid CylinderNodalTiling CylinderNodalPolarization CylinderNodalJets
  CylinderNodalIntegration CylinderRadialConjugation MovingWindowForms

def gridPoint (upper : ℝ) (cell : Cell .cylinder) (time angle : ℝ) : ℝ × ℝ :=
  (point (start upper) (width upper) cell.row.val time, point 0 height cell.col.val angle)

private theorem unit_congr {first second : Field ℝ}
    (h : ∀ time ∈ Ioo 0 1, ∀ angle ∈ Ioo 0 1, first time angle = second time angle) :
    squareIntegral first = squareIntegral second := by
  unfold squareIntegral
  simp_rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))] with time ht
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))] with angle ha using h time ht angle ha

private theorem at_grid (upper : ℝ) (cell : Cell .cylinder) (node : Fin 14280) (time angle : ℝ) :
    atPhysical upper cell node (gridPoint upper cell time angle) = unitJet cell node time angle := by
  simp only [atPhysical, gridPoint, local_point _ (width_pos upper).ne', local_point _ height_pos.ne']

private theorem transform_add (param ref upper radial : ℝ) (first second : Jet) :
    transform param ref upper radial (first + second) =
      transform param ref upper radial first + transform param ref upper radial second := by
  ext axis
  · fin_cases axis <;> simp [transform] <;> ring
  · rfl

private theorem polar_scale_both (form : Form) (scalar : ℝ) (first second : Jet) :
    polar form (scalar • first) (scalar • second) = scalar ^ 2 * polar form first second := by
  unfold polar
  rw [← smul_add, eval_scale, eval_scale, eval_scale]
  ring

private theorem unadjusted_eval (moving : MovingData) (param ref upper shift : ℝ) (flux : Flux)
    (cell : Cell .cylinder) (time angle : ℝ) (jet : Jet) :
    let pos := gridPoint upper cell time angle
    evaluate (cylinderCellForm moving param ref upper shift flux false cell time angle) jet =
      radialMass ref pos.1 * width upper * height * Real.cos (3 * pos.2) / cell.weight time angle *
      evaluate (shiftedForm moving param shift pos.1 pos.2) (transform param ref upper pos.1 jet) := by
  simp only [cylinderCellForm, Bool.false_eq_true, ite_false, evaluate, eval_transport,
    gridPoint, point, zero_add, radialMass, width, height, start, transform, transport]

private theorem exact_polar (moving : MovingData) {param ref : ℝ} (hparam : 0 ≤ param) (href : 0 ≤ ref)
    (upper shift : ℝ) (flux : Flux) (cell : Cell .cylinder) (first second : Fin 14280) (time angle : ℝ)
    (ha : angle ∈ Ioo 0 1) :
    let pos := gridPoint upper cell time angle
    width upper * height * polarized moving param shift (physicalJet param ref upper cell first)
      (physicalJet param ref upper cell second) pos = cell.weight time angle *
      polar (cylinderCellForm moving param ref upper shift flux false cell time angle)
        (unitJet cell first time angle) (unitJet cell second time angle) := by
  have homega : cell.weight time angle ≠ 0 := by
    simp only [Cell.weight, one_mul]
    split <;> linarith [ha.2]
  dsimp only
  simp only [polarized, physicalJet, at_grid, polar_scale_both, weight]
  unfold polar
  simp only [unadjusted_eval, transform_add]
  have hm := scale_mass hparam href (gridPoint upper cell time angle).1
  rw [← hm]
  field_simp [homega]

private theorem cell_hat_pair (fields : Field Form) (cell : Cell .cylinder) (first second : Fin 14280) :
    cellBilinear fields cell.weight (trialHat cell first) (trialHat cell second) =
      squareIntegral (fun time angle => cell.weight time angle *
      polar (fields time angle) (unitJet cell first time angle) (unitJet cell second time angle)) := by
  apply congrArg squareIntegral
  funext time angle
  dsimp only
  rw [hat_derivs, hat_derivs]
  change _ = _ * ((_ - _ - _) / 2)
  simp only [evaluate, Prod.fst_add, Prod.snd_add, unitJet]
  ring

theorem integrated_pair (moving : MovingData) {param ref : ℝ} (hparam : 0 ≤ param) (href : 0 ≤ ref)
    (upper shift : ℝ) (flux : Flux) (hc : coefficientControl moving param shift)
    (cell : Cell .cylinder) (first second : Fin 14280) :
    (∫ pos in box upper cell, polarized moving param shift (physicalJet param ref upper cell first)
      (physicalJet param ref upper cell second) pos) =
    cellBilinear (cylinderCellForm moving param ref upper shift flux false cell) cell.weight
      (trialHat cell first) (trialHat cell second) := by
  rw [box_pullback upper cell _ (integrable_polarized hparam hc upper cell
      (continuous_physicalJet hparam href ..) (continuous_physicalJet hparam href ..)), cell_hat_pair]
  apply unit_congr
  intro time _ angle ha
  exact exact_polar moving hparam href upper shift flux cell first second time angle ha

end Cartan.CylinderNodalCellPairing
