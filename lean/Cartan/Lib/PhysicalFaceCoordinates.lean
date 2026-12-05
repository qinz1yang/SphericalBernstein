import Cartan.Lib.PhysicalChamberForms

noncomputable section

open Set MeasureTheory
open scoped ContDiff Matrix

namespace Cartan.PhysicalFaceCoordinates

open PhysicalChamberForms

def coord (scale : ℝ) (parts row : ℕ) (time : ℝ) :=
  scale * Real.arctan ((row + time) / parts)

def jac (scale : ℝ) (parts row : ℕ) (time : ℝ) :=
  scale / (parts * (1 + ((row + time) / parts) ^ 2))

theorem coord_deriv (scale : ℝ) (parts row : ℕ) (time : ℝ) :
    HasDerivAt (coord scale parts row) (jac scale parts row time) time := by
  have affine := (((hasDerivAt_id time).const_add (row : ℝ)).div_const (parts : ℝ))
  change HasDerivAt (fun time : ℝ => scale * Real.arctan ((row + time) / parts)) _ time
  convert (((Real.hasDerivAt_arctan _).comp time affine).const_mul scale) using 1 <;>
    simp [jac, div_eq_mul_inv, mul_comm]

theorem coord_continuous (scale : ℝ) (parts row : ℕ) : Continuous (coord scale parts row) :=
  continuous_iff_continuousAt.mpr fun time => (coord_deriv scale parts row time).continuousAt

theorem jac_continuous (scale : ℝ) {parts : ℕ} (positive : 0 < parts) (row : ℕ) :
    Continuous (jac scale parts row) := by
  unfold jac
  fun_prop (disch := first | positivity | intro _; positivity)

theorem sum_coordinate_integrals {parts : ℕ} (positive : 0 < parts) (scale : ℝ)
    {field : ℝ → ℝ} (regular : Continuous field) :
    ∑ row : Fin parts, (∫ time in (0 : ℝ)..1,
      field (coord scale parts row time) * jac scale parts row time) =
    ∫ angle in (0 : ℝ)..scale * (Real.pi / 4), field angle := by
  let node (row : ℕ) := coord scale parts row 0
  have step (row : Fin parts) : (∫ time in (0 : ℝ)..1,
      field (coord scale parts row time) * jac scale parts row time) =
      ∫ angle in node row..node (row.val + 1), field angle := by
    have changeVar := intervalIntegral.integral_comp_mul_deriv (a := (0 : ℝ)) (b := 1)
      (fun time _ => coord_deriv scale parts row time) (jac_continuous scale positive row).continuousOn regular
    simpa [node, coord, Function.comp_def] using changeVar
  simp_rw [step]
  rw [Fin.sum_univ_eq_sum_range (fun row => ∫ angle in node row..node (row + 1), field angle),
    intervalIntegral.sum_integral_adjacent_intervals (fun _ _ => regular.intervalIntegrable ..)]
  simp [node, coord, positive.ne', Real.arctan_one]

def point {dim : ℕ} (cell : Cell (.physical dim)) (time angle : ℝ) : ℝ × ℝ :=
  (coord 2 512 cell.row time, coord (2 / 3) 128 cell.col angle)

def pull {dim : ℕ} (cell : Cell (.physical dim)) (test : tests) : Field ℝ :=
  fun time angle => test.val (point cell time angle)

theorem test_regular (test : tests) :
    ContDiff ℝ ∞ test.val ∧ tsupport test.val ⊆ chamber := by
  obtain ⟨test, member⟩ := test
  change ContDiff ℝ ∞ test ∧ tsupport test ⊆ chamber
  induction member using Submodule.span_induction with
  | mem field member => exact ⟨member.1, member.2.2⟩
  | zero => exact ⟨contDiff_const, by simp⟩
  | add first second _ _ firstBound secondBound =>
    exact ⟨firstBound.1.add secondBound.1,
      (tsupport_add first second).trans (union_subset firstBound.2 secondBound.2)⟩
  | smul scalar field _ bound => exact ⟨bound.1.const_smul scalar,
      (tsupport_smul_subset_right (fun _ => scalar) field).trans bound.2⟩

theorem formOf_eval (factor potential rateTime rateAngle : ℝ) (matrix : SqMat 2)
    (velocity : Coords 2) (height : ℝ) :
    let density := fun (vel : Coords 2) (value : ℝ) => factor *
      (quadratic matrix ![vel 0 / rateTime, vel 1 / rateAngle] - potential * value ^ 2)
    (formOf density).eval velocity height = density velocity height ∧ (formOf density).linear = 0 := by
  constructor
  · simp [Form.eval, formOf, quadratic, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Pi.single_apply, Matrix.of_apply]
    ring
  · ext index
    fin_cases index <;> simp [formOf, quadratic, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Pi.single_apply] <;> ring

theorem weight_pos {dim : ℕ} (cell : Cell (.physical dim)) {time angle : ℝ}
    (inside : unitSquare time angle) : 0 < cell.weight time angle := by
  have ht := inside.1.1
  have htr := sub_pos.mpr inside.1.2
  have har := sub_pos.mpr inside.2.2
  simp only [Cell.weight]
  split_ifs <;> positivity

def density {dim : ℕ} (center : PhysicalCenter) (alpha shift : ℝ) (test : tests)
    (pair : ℝ × ℝ) : ℝ :=
  let geom := geometry dim center pair.1 pair.2
  let jet := fun axis => derivAxis axis (fun beta label => test.val (beta, label)) pair.1 pair.2
  geom.density * (quadratic geom.metric⁻¹ jet - (alpha * geom.potential + shift) * test.val pair ^ 2)

def jet (test : tests) (pair : ℝ × ℝ) (axis : Fin 2) :=
  derivAxis axis (fun beta label => test.val (beta, label)) pair.1 pair.2

theorem jet_eq (test : tests) (pair : ℝ × ℝ) (axis : Fin 2) :
    jet test pair axis = fderiv ℝ test.val pair (if axis = 0 then (1, 0) else (0, 1)) := by
  obtain ⟨beta, label⟩ := pair
  have diff := (test_regular test).1.differentiable (by simp)
  fin_cases axis
  · exact ((diff (beta, label)).hasFDerivAt.comp_hasDerivAt beta
      ((hasDerivAt_id beta).prodMk (hasDerivAt_const beta label))).deriv
  · exact ((diff (beta, label)).hasFDerivAt.comp_hasDerivAt label
      ((hasDerivAt_const label beta).prodMk (hasDerivAt_id label))).deriv

theorem continuous_jet (test : tests) (axis : Fin 2) : Continuous (fun pair => jet test pair axis) := by
  simp_rw [jet_eq]
  exact ((test_regular test).1.continuous_fderiv (by simp)).clm_apply continuous_const

theorem density_continuous {dim : ℕ} {center : PhysicalCenter}
    (regular : ChamberBounds dim center) (alpha shift : ℝ) (test : tests) :
    Continuous (density (dim := dim) center alpha shift test) := by
  have inside : IsOpen chamber := isOpen_Ioo.prod isOpen_Ioo
  obtain ⟨smooth, supported⟩ := test_regular test
  have form_eq (pair : ℝ × ℝ) : density (dim := dim) center alpha shift test pair =
      (geometry dim center pair.1 pair.2).density * (quadratic (geometry dim center pair.1 pair.2).metric⁻¹
        (jet test pair) - (alpha * (geometry dim center pair.1 pair.2).potential + shift) * test.val pair ^ 2) := rfl
  refine ContinuousOn.continuous_of_tsupport_subset ?_ inside ?_
  · change ContinuousOn (fun pair => density (dim := dim) center alpha shift test pair) chamber
    simp only [form_eq, quadratic, dotProduct, Matrix.mulVec]
    obtain ⟨hd, hm, hp⟩ := regular.regular
    have entry (first second : Fin 2) : ContinuousOn (fun pair : ℝ × ℝ =>
        (geometry dim center pair.1 pair.2).metric⁻¹ first second) chamber :=
      (continuousOn_pi.mp (continuousOn_pi.mp hm first) second)
    have hj := continuous_jet test
    exact hd.mul ((continuousOn_finsetSum _ fun first _ => (hj first).continuousOn.mul
      (continuousOn_finsetSum _ fun second _ => (entry first second).mul (hj second).continuousOn)).sub
      (((continuousOn_const.mul hp).add continuousOn_const).mul (smooth.continuous.continuousOn.pow 2)))
  · apply Subset.trans _ supported
    apply closure_minimal _ (isClosed_tsupport _)
    intro pair hpair
    contrapose! hpair
    have hz : jet test pair = 0 := by
      ext axis
      rw [jet_eq, fderiv_of_notMem_tsupport ℝ hpair]
      simp
    simp [Function.mem_support, form_eq, hz, image_eq_zero_of_notMem_tsupport hpair, quadratic]

theorem pull_jet {dim : ℕ} (cell : Cell (.physical dim)) (test : tests) (time angle : ℝ) :
    derivAxis 0 (pull cell test) time angle = jet test (point cell time angle) 0 * jac 2 512 cell.row time ∧
    derivAxis 1 (pull cell test) time angle = jet test (point cell time angle) 1 * jac (2/3) 128 cell.col angle := by
  have smooth := (test_regular test).1
  have diff := smooth.differentiable (by simp)
  have first : Differentiable ℝ (fun beta : ℝ => test.val (beta, coord (2/3) 128 cell.col angle)) :=
    diff.comp (differentiable_id.prodMk (differentiable_const _))
  have second : Differentiable ℝ (fun label : ℝ => test.val (coord 2 512 cell.row time, label)) :=
    diff.comp ((differentiable_const _).prodMk differentiable_id)
  constructor
  · exact (((first _).hasDerivAt).comp time (coord_deriv 2 512 cell.row time)).deriv
  · exact (((second _).hasDerivAt).comp angle (coord_deriv (2/3) 128 cell.col angle)).deriv

def cellEnergy {dim : ℕ} (center : PhysicalCenter) (alpha shift : ℝ) (cell : Cell (.physical dim))
    (test : tests) : ℝ := squareIntegral fun time angle => cell.weight time angle *
      (physicalCellForm dim center alpha shift cell time angle).eval
        (fun axis => derivAxis axis (pull cell test) time angle) (pull cell test time angle)

theorem weighted_cell_eval {dim : ℕ} (center : PhysicalCenter) (alpha shift : ℝ)
    (cell : Cell (.physical dim)) (test : tests) {time angle : ℝ} (inside : unitSquare time angle) :
    cell.weight time angle * (physicalCellForm dim center alpha shift cell time angle).eval
        (fun axis => derivAxis axis (pull cell test) time angle) (pull cell test time angle) =
      density (dim := dim) center alpha shift test (point cell time angle) * jac (2/3) 128 cell.col angle *
        jac 2 512 cell.row time := by
  let radial := jac 2 512 cell.row time
  let angular := jac (2 / 3) 128 cell.col angle
  let loc := point cell time angle
  let geom := geometry dim center loc.1 loc.2
  let weight := cell.weight time angle
  let velocities := fun axis => derivAxis axis (pull cell test) time angle
  have radial_pos : 0 < radial := by dsimp [radial, jac]; positivity
  have angular_pos : 0 < angular := by dsimp [angular, jac]; positivity
  have hw : weight ≠ 0 := (weight_pos cell inside).ne'
  have ang_eq : 2 / (3 * 128 * (1 + ((cell.col.val + angle) / 128) ^ 2)) = angular := by
    unfold angular jac
    push_cast
    rw [div_div, mul_assoc]
  have velocities_eq : ![velocities 0 / radial, velocities 1 / angular] = jet test loc := by
    have bounds := pull_jet cell test time angle
    ext axis
    fin_cases axis <;> simp [velocities, bounds, loc, radial, angular, radial_pos.ne', angular_pos.ne']
  unfold physicalCellForm
  dsimp only
  rw [ang_eq]
  change weight * (formOf fun vel value => geom.density * radial * angular / weight *
    (quadratic geom.metric⁻¹ ![vel 0 / radial, vel 1 / angular] -
      (alpha * geom.potential + shift) * value ^ 2)).eval velocities (test.val loc) = _
  rw [(formOf_eval _ _ _ _ _ _ _).1]
  dsimp only
  rw [velocities_eq]
  change _ = (geom.density * (quadratic geom.metric⁻¹ (jet test loc) -
    (alpha * geom.potential + shift) * test.val loc ^ 2)) * angular * radial
  field_simp [hw]

theorem physicalCellForm_linear {dim : ℕ} (center : PhysicalCenter) (alpha shift : ℝ)
    (cell : Cell (.physical dim)) (time angle : ℝ) :
    (physicalCellForm dim center alpha shift cell time angle).linear = 0 :=
  (formOf_eval _ _ _ _ _ 0 0).2

theorem sum_cell_energy {dim : ℕ} {center : PhysicalCenter} (regular : ChamberBounds dim center)
    (alpha shift : ℝ) (test : tests) :
    ∑ cell, cellEnergy (dim := dim) center alpha shift cell test = form dim center alpha shift test := by
  let field := density (dim := dim) center alpha shift test
  have cont : Continuous field := density_continuous regular alpha shift test
  let integrand (row col : ℕ) (time angle : ℝ) :=
    field (coord 2 512 row time, coord (2/3) 128 col angle) * jac (2/3) 128 col angle * jac 2 512 row time
  have continuous_pair (row col : ℕ) : Continuous (Function.uncurry (integrand row col)) :=
    ((cont.comp (((coord_continuous ..).comp continuous_fst).prodMk
      ((coord_continuous ..).comp continuous_snd))).mul
      ((jac_continuous _ (by decide : 0 < 128) col).comp continuous_snd)).mul
      ((jac_continuous _ (by decide : 0 < 512) row).comp continuous_fst)
  let toPair : Cell (.physical dim) ≃ Fin 512 × Fin 128 :=
    ⟨fun cell => (cell.row, cell.col), fun pair => ⟨pair.1, pair.2⟩, fun _ => rfl, fun _ => rfl⟩
  have grid := Fintype.sum_equiv toPair (fun cell => cellEnergy center alpha shift cell test)
    (fun pair => squareIntegral (integrand pair.1 pair.2)) (fun cell => by
      apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
      intro time ht
      apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
      intro angle ha
      exact weighted_cell_eval center alpha shift cell test ⟨ht, ha⟩)
  rw [grid, Fintype.sum_prod_type]
  let innerField (beta : ℝ) := ∫ label in (0 : ℝ)..Real.pi/6, field (beta, label)
  have inner_cont : Continuous innerField :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun beta label =>
      field (beta, label)) cont _ _
  have row_eq (row : Fin 512) : (∑ col : Fin 128, squareIntegral (integrand row col)) =
      ∫ time in (0 : ℝ)..1, innerField (coord 2 512 row time) * jac 2 512 row time := by
    unfold squareIntegral
    rw [← intervalIntegral.integral_finsetSum (f := fun col : Fin 128 => fun time =>
      ∫ angle in (0 : ℝ)..1, integrand row col time angle) (fun col _ =>
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (continuous_pair row col) _ _).intervalIntegrable ..)]
    apply intervalIntegral.integral_congr
    intro time _
    simp only [integrand, intervalIntegral.integral_mul_const, ← Finset.sum_mul]
    rw [sum_coordinate_integrals (field := fun label => field (coord 2 512 row time, label))
      (by decide : 0 < 128) (2/3) (cont.comp (continuous_const.prodMk continuous_id))]
    rw [show (2/3 : ℝ) * (Real.pi/4) = Real.pi/6 by ring]
  simp_rw [row_eq]
  rw [sum_coordinate_integrals (by decide : 0 < 512) _ inner_cont]
  change (∫ beta in (0 : ℝ)..2 * (Real.pi/4), innerField beta) = ∫ beta in (0 : ℝ)..Real.pi/2, innerField beta
  rw [show (2 : ℝ) * (Real.pi/4) = Real.pi/2 by ring]

end Cartan.PhysicalFaceCoordinates
