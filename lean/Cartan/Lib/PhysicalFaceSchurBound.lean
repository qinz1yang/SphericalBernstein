import Cartan.Lib.PhysicalFaceCellEnergy

noncomputable section

open Matrix
open scoped Matrix

namespace Cartan.PhysicalFaceSchurBound

open PhysicalChamberForms PhysicalFaceCoordinates PhysicalSharedFaceMeans PhysicalFaceCellEnergy
open FaceBoxAverages FacePotentialEstimate FaceSchurCompletion PhysicalFaceMoments PhysicalFaceCoefficients

variable {dim : ℕ} {center : PhysicalCenter} {alpha shift : ℝ}

def indicator (cell : Cell (.physical dim)) : Coords 4 := fun face => if cell.present face then 1 else 0

theorem constant_mode_bound (regular : ChamberBounds dim center) (cell : Cell (.physical dim))
    (bounds : LocalBounds) (valid : bounds.valid cell (physicalCellForm dim center alpha shift cell)) (test : tests) :
    let field := physicalCellForm dim center alpha shift cell
    let energy := raw cell (principalEnergy center alpha shift cell test)
    let mean := cell.average (pull cell test)
    squareIntegral cell.weight * (bounds.eta * energy - (cell.average (bounds.pot field) + bounds.tau) * mean^2) ≤
      cellEnergy center alpha shift cell test := by
  let chosen := comparisonPot regular cell bounds valid
  let orig := physicalPot regular cell bounds valid
  let value := height cell test
  let field := physicalCellForm dim center alpha shift cell
  let energy := raw cell (principalEnergy center alpha shift cell test)
  let mean := expect cell value
  let variance := expect cell ((value - constant mean)^2)
  have conditions := valid
  obtain ⟨pointwise, _, _, variance_pos, _, oscillation_bound, tau_nn, exactZero, _, eta_bound, _, _⟩ := conditions
  have value_eq : mean = cell.average (pull cell test) := expect_eq cell value
  have chosen_eq : expect cell chosen = cell.average (bounds.pot field) := by
    rw [expect_eq]
    simp only [chosen, comparisonPot_apply, field]
  have bounds_pot (pair : Point) (inside : pair ∈ box) : orig.val pair ≤ chosen.val pair ∧ chosen.val pair ≤ bounds.upperPot := by
    have upper := (pointwise pair.1 pair.2 inside).2.1
    cases h : bounds.useUpper <;> simp [orig, chosen, comparisonPot, h, physicalPot, constant, upper]
  have osc : expect cell ((chosen - constant (expect cell chosen))^2) ≤ bounds.oscillation^2 := by
    rw [expect_eq cell ((chosen - constant (expect cell chosen))^2), chosen_eq]
    change cell.average (fun t a => (chosen.val (t,a) - cell.average (bounds.pot field))^2) ≤ _
    simpa only [chosen, comparisonPot_apply] using oscillation_bound
  have cap := centered_potential cell chosen value bounds.upperPot bounds.oscillation bounds.tau
    (fun pair inside => (bounds_pot pair inside).2) osc tau_nn exactZero
  let loss := max 0 bounds.upperPot + bounds.oscillation^2 / bounds.tau
  have loss_nn : 0 ≤ loss := add_nonneg (le_max_left ..) (div_nonneg (sq_nonneg _) tau_nn)
  have ve : variance ≤ bounds.variance * energy := variance_energy regular cell bounds valid test
  have vnonneg : 0 ≤ variance := expect_square_nonneg cell _
  have enonneg : 0 ≤ energy := nonneg_of_mul_nonneg_right (vnonneg.trans ve) variance_pos
  have eta : bounds.eta ≤ 1 - loss * bounds.variance := by
    apply eta_bound.trans
    unfold loss
    simp only [div_eq_mul_inv]
    linarith [Real.sqrt_nonneg (bounds.variance * bounds.driftBound)]
  have pot_le := expect_le cell (orig * value^2) (chosen * value^2) (fun pair inside =>
    mul_le_mul_of_nonneg_right (bounds_pot pair inside).1 (sq_nonneg (value.val pair)))
  change expect cell (chosen * value^2) ≤ loss * variance + (expect cell chosen + bounds.tau) * mean^2 at cap
  rw [chosen_eq] at cap
  have energy_id := (principal_integral regular cell bounds valid test).2
  dsimp only
  rw [energy_id, ← value_eq]
  apply mul_le_mul_of_nonneg_left _ (mass_pos cell).le
  change bounds.eta * energy - (cell.average (bounds.pot field) + bounds.tau) * mean^2 ≤ energy - expect cell (orig * value^2)
  nlinarith only [mul_le_mul_of_nonneg_right eta enonneg, mul_le_mul_of_nonneg_left ve loss_nn, cap, pot_le]

theorem gram_bound (dim_pos : 0 < dim) (regular : ChamberBounds dim center) (cell : Cell (.physical dim))
    (bounds : LocalBounds) (valid : bounds.valid cell (physicalCellForm dim center alpha shift cell)) (test : tests) :
    quadratic bounds.gramUpper⁻¹ (localFace cell test - (cell.average (pull cell test)) • indicator cell) ≤
      raw cell (principalEnergy center alpha shift cell test) := by
  let field := physicalCellForm dim center alpha shift cell
  let inverse (row col : Fin 2) : bounded := ⟨_, dual_entry_regular regular cell alpha shift bounds valid row col⟩
  let moments : Coords 4 := fun face => expect cell (shape cell face * gradient cell test (faceAxis face))
  have moment_eq : moments = localFace cell test - (cell.average (pull cell test)) • indicator cell := by
    funext face
    have eq := moment dim_pos cell test face
    change expect cell (shape cell face * gradient cell test (faceAxis face)) = _
    rw [expect_eq]
    apply eq.trans
    by_cases present : cell.present face = true <;> simp [indicator, present]
  have gram_eq : (Matrix.of fun first second : Fin 4 => expect cell (shape cell first * shape cell second *
      inverse (faceAxis first) (faceAxis second))) = localGram cell field := by
    ext first second
    exact expect_eq cell _
  have conditions := valid
  obtain ⟨pointwise, _, _, _, _, _, _, _, _, _, gramPos, gramUpper⟩ := conditions
  rw [← moment_eq]
  apply inverse_gram_bound gramPos gramUpper moments
  intro coeff
  have dual := FaceMomentGradient.integrated_dual cell (fun pair : Point => (field pair.1 pair.2).principal)
    (fun pair inside => (pointwise _ _ inside).1) (gradient cell test) (shape cell) inverse
    (fun _ _ _ => rfl) (principal_integral regular cell bounds valid test).1 coeff
  rw [gram_eq] at dual
  exact dual

theorem schur_eq (center : PhysicalCenter) (alpha shift : ℝ) (cell : Cell (.physical dim)) (bounds : LocalBounds) :
    let field := physicalCellForm dim center alpha shift cell
    let principal := bounds.eta • bounds.gramUpper⁻¹
    let coupled := principal *ᵥ indicator cell
    let pivot := quadratic principal (indicator cell) - (cell.average (bounds.pot field) + bounds.tau)
    localSchur bounds cell field = (pivot, Matrix.of fun first second => squareIntegral cell.weight *
      (principal first second - coupled first * coupled second / pivot)) := by
  have zero_avg : cell.average (fun _ _ => 0) = 0 := by simp [Cell.average, squareIntegral]
  simp [localSchur, physicalCellForm_linear, zero_avg, quadratic]
  exact ⟨rfl, rfl⟩

theorem cell_minorant (dim_pos : 0 < dim) (regular : ChamberBounds dim center) (cell : Cell (.physical dim))
    (bounds : LocalBounds) (valid : bounds.valid cell (physicalCellForm dim center alpha shift cell))
    (pivot_pos : 0 < (localSchur bounds cell (physicalCellForm dim center alpha shift cell)).1) (test : tests) :
    quadratic (localSchur bounds cell (physicalCellForm dim center alpha shift cell)).2
      (CertifiedFaceInertia.incidence cell *ᵥ faceMeans dim test) ≤ cellEnergy center alpha shift cell test := by
  let principal := bounds.eta • bounds.gramUpper⁻¹
  let mean := cell.average (pull cell test)
  let cost := cell.average (bounds.pot (physicalCellForm dim center alpha shift cell)) + bounds.tau
  let moments := localFace cell test - mean • indicator cell
  have cond := valid
  obtain ⟨_, _, _, _, _, _, _, _, eta_pos, _, gramPos, _⟩ := cond
  have symm : bounds.gramUpper⁻¹.IsSymm := by
    simpa [Matrix.IsHermitian, Matrix.IsSymm] using gramPos.inv.isHermitian
  rw [schur_eq] at pivot_pos ⊢
  rw [shared]
  apply (eliminate_mean principal (symm.smul bounds.eta) (indicator cell) (localFace cell test) mean cost
    (squareIntegral cell.weight) (mass_pos cell).le pivot_pos).trans
  apply le_trans _ (constant_mode_bound regular cell bounds valid test)
  apply mul_le_mul_of_nonneg_left _ (mass_pos cell).le
  apply sub_le_sub_right
  change quadratic (bounds.eta • bounds.gramUpper⁻¹) moments ≤ _
  simp only [quadratic, smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (gram_bound dim_pos regular cell bounds valid test) eta_pos.le

end Cartan.PhysicalFaceSchurBound
