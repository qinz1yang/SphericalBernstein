import Cartan.Lib.PhysicalChamberEndpointKernel

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace Cartan.PhysicalChamberEndpointEstimate

open PhysicalChamberForms PhysicalTrialQuadrature PhysicalDistanceHomotopy PhysicalSignedChamberIndex
open PhysicalDistanceMassForms (FiberModel ModelAgrees SignedHeight HasFiberEstimates fiberPotential
  fiberTrace areaRatio)

variable {dim : ℕ} {center : PhysicalCenter} {normal : Vec (dim + 6) → Vec (dim + 6)}

theorem density_positive (bounds : ChamberBounds dim center) {point : ℝ × ℝ} (member : point ∈ chamber) :
    0 < (geometry dim center point.1 point.2).density := by
  obtain ⟨lower, _, positive, _, compare⟩ := bounds.comparison
  have sine := Real.sin_pos_of_pos_of_lt_pi member.1.1 (by linarith [member.1.2, Real.pi_pos])
  have cosine := Real.cos_pos_of_mem_Ioo (show point.1 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) from
    ⟨by linarith [member.1.1, Real.pi_pos], member.1.2⟩)
  have angle := Real.cos_pos_of_mem_Ioo (show 3 * point.2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) from
    ⟨by linarith [member.2.1, Real.pi_pos], by linarith [member.2.2]⟩)
  have source : 0 < sourceDensity dim point.1 point.2 := by unfold sourceDensity; positivity
  exact (mul_pos positive source).trans_le (compare _ _ member).1

private theorem mass_le_energy (bounds : ChamberBounds dim center) (field : Fields dim center)
    {point : ℝ × ℝ} (member : point ∈ chamber) :
    (geometry dim center point.1 point.2).density * field.val point ^ 2 ≤
      pair dim center (-1) 0 field.val field.val point := by
  obtain ⟨lower, _, positive, _, compare⟩ := bounds.comparison
  have kinetic := ((compare _ _ member).2.2 (jet field.val point)).1
  have nonneg : 0 ≤ quadratic (geometry dim center point.1 point.2).metric⁻¹ (jet field.val point) :=
    (mul_nonneg positive.le (add_nonneg (sq_nonneg _) (sq_nonneg _))).trans kinetic
  have potential := (bounds.curvature _ _ member).1
  have one : (1 : ℝ) ≤ (geometry dim center point.1 point.2).potential := by exact_mod_cast
    (show (1 : ℝ) ≤ ↑(dim + 4) by exact_mod_cast (show 1 ≤ dim + 4 by omega)).trans potential
  apply mul_le_mul_of_nonneg_left _ (density_positive bounds member).le
  dsimp only [quadratic] at nonneg
  linarith only [nonneg, mul_le_mul_of_nonneg_right one (sq_nonneg (field.val point))]

theorem energy_positive [NeZero dim] (dim_ge : 2 ≤ dim) (tube : PhysicalSignedTube.SignedTube dim center normal)
    (bounds : ChamberBounds dim center) (field : Fields dim center) (hne : field ≠ 0) :
    0 < value dim center (-1) 0 field := by
  obtain ⟨approx⟩ := field_approximation tube dim_ge field
  let energy := pair dim center (-1) 0 field.val field.val
  have integrable : Integrable energy rectangle :=
    (PhysicalChamberCoreDensity.mixed_convergence dim_ge bounds (-1) 0 approx approx).2.1
  have nonneg : 0 ≤ᵐ[rectangle] energy := by
    filter_upwards [ae_interior] with point member
    exact (mul_nonneg (density_positive bounds member).le (sq_nonneg _)).trans (mass_le_energy bounds field member)
  change 0 < ∫ point, energy point ∂rectangle
  by_contra! bad
  have zero := (integral_eq_zero_iff_of_nonneg_ae nonneg integrable).mp
    (le_antisymm bad (integral_nonneg_of_ae nonneg))
  have off : field.val =ᵐ[rectangle] 0 := by
    filter_upwards [zero, ae_interior] with point hz member
    have bound := mass_le_energy bounds field member
    change energy point = 0 at hz
    change _ ≤ energy point at bound
    rw [hz] at bound
    have sqZero := nonpos_of_mul_nonpos_right bound (density_positive bounds member)
    change field.val point = 0
    nlinarith only [sqZero, sq_nonneg (field.val point)]
  rw [rectangle_eq] at off
  have inside : IsOpen chamber := isOpen_Ioo.prod isOpen_Ioo
  have allZero : EqOn field.val 0 chamber := Measure.eqOn_of_ae_eq off
    (fun point member => (field_differentiable tube field member).continuousAt.continuousWithinAt) continuousOn_const
    (by rw [inside.interior_eq]; exact subset_closure)
  apply hne
  apply Subtype.ext
  funext point
  by_cases member : point ∈ chamber
  · exact allZero member
  · obtain ⟨height, equal⟩ := field.property
    rw [← equal]
    exact indicator_of_notMem member _

def fieldJet (model : FiberModel dim) (field : Fields dim center) (point : ℝ × ℝ) : PhysicalDistanceMassForms.Jet (dim + 4) :=
  (field.val point, model.liftSlope point.1 point.2 (jet field.val point))

def fiberHessian (model : FiberModel dim) (height : SignedHeight dim center)
    (left right : Fields dim center) (point : ℝ × ℝ) : ℝ :=
  (geometry dim center point.1 point.2).density * iteratedFDeriv ℝ 2 (areaRatio (model.curv point.1 point.2))
    (model.jet center height.val point.1 point.2) ![fieldJet model left point, fieldJet model right point]

theorem diagonal_error [NeZero dim] (tube : PhysicalSignedTube.SignedTube dim center normal)
    (bounds : ChamberBounds dim center) (model : FiberModel dim) (agrees : ModelAgrees model center)
    (est : HasFiberEstimates (dim + 4)) (height : SignedHeight dim center)
    (gate : Gate dim center height.val (1 / 2000)) (field : Fields dim center) (point : ℝ × ℝ)
    (member : point ∈ chamber) :
    |fiberHessian model height field field point - pair dim center 1 0 field.val field.val point| ≤
      (1 / 100 : ℝ) * pair dim center (-1) 0 field.val field.val point := by
  let geom := geometry dim center point.1 point.2
  let curv := model.curv point.1 point.2
  let base := model.jet center height.val point.1 point.2
  let dir := fieldJet model field point
  obtain ⟨hpot, htrace, lift, graph⟩ := agrees point.1 point.2 member
  obtain ⟨vlo, vhi, trace⟩ := bounds.curvature _ _ member
  have potOne : 1 ≤ fiberPotential curv := by
    rw [hpot]
    exact (show (1 : ℝ) ≤ ↑(dim + 4) by exact_mod_cast (show 1 ≤ dim + 4 by omega)).trans vlo
  have potHigh : fiberPotential curv ≤ 4393 := hpot.le.trans (vhi.trans (by split <;> norm_num))
  have traceSmall : |fiberTrace curv| ≤ 1 / 10 ^ 8 := by
    rw [htrace]; exact trace.trans (by split <;> norm_num)
  have hb : point.1 ∈ Icc 0 (Real.pi / 2) := Ioo_subset_Icc_self member.1
  have hl : point.2 ∈ Icc (-(Real.pi / 6)) (Real.pi / 6) :=
    ⟨by linarith [member.2.1, Real.pi_pos], member.2.2.le⟩
  have short : |sectionHeight dim center height.val point.1 point.2| ≤ 1 / 320000 := by
    unfold sectionHeight
    linarith only [gate.1 _ (PhysicalHeightSection.section_mem tube hb hl)]
  have gauge := (graph height (short.trans (by norm_num))).2.symm.le.trans (gate.2 _ _ member)
  have estimate := (est curv potHigh traceSmall base short gauge).1 1 (by constructor <;> norm_num) dir
  simp only [one_smul, mul_one] at estimate
  have traceSq : fiberTrace curv ^ 2 ≤ (1 / 10 ^ 8 : ℝ) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) traceSmall 2
  have gain : 15 / 1995 + fiberTrace curv ^ 2 / fiberPotential curv ≤ (1 / 100 : ℝ) := by
    linarith only [traceSq, div_le_self (sq_nonneg (fiberTrace curv)) potOne]
  have dirEnergy : 0 ≤ ‖dir.2‖ ^ 2 + fiberPotential curv * dir.1 ^ 2 :=
    add_nonneg (sq_nonneg _) (mul_nonneg (zero_le_one.trans potOne) (sq_nonneg _))
  have bounded := estimate.trans (mul_le_mul_of_nonneg_right gain dirEnergy)
  have centerValue (alpha : ℝ) : pair dim center alpha 0 field.val field.val point = geom.density *
      (‖dir.2‖ ^ 2 - alpha * fiberPotential curv * dir.1 ^ 2) := by
    change _ = _ * (‖model.liftSlope _ _ _‖ ^ 2 - _ * _ * field.val point ^ 2)
    rw [lift, hpot]
    simp only [pair, geom, quadratic, sq, add_zero, mul_assoc]
  rw [centerValue, centerValue]
  change |geom.density * _ - geom.density * _| ≤ _
  rw [← mul_sub, abs_mul, abs_of_pos (density_positive bounds member)]
  simpa only [one_mul, neg_one_mul, neg_mul, sub_neg_eq_add, mul_left_comm (1 / 100 : ℝ)] using
    mul_le_mul_of_nonneg_left bounded (density_positive bounds member).le

theorem integrated_error [NeZero dim] (dim_ge : 2 ≤ dim) (tube : PhysicalSignedTube.SignedTube dim center normal)
    (bounds : ChamberBounds dim center) (model : FiberModel dim) (agrees : ModelAgrees model center)
    (est : HasFiberEstimates (dim + 4)) (height : SignedHeight dim center)
    (gate : Gate dim center height.val (1 / 2000)) (field : Fields dim center) (hne : field ≠ 0)
    (integrable : Integrable (fiberHessian model height field field) rectangle) :
    |PhysicalTrialQuadrature.integral (fiberHessian model height field field) - value dim center 1 0 field| <
      value dim center (-1) 0 field / 64 := by
  obtain ⟨approx⟩ := field_approximation tube dim_ge field
  let density := fun alpha => pair dim center alpha 0 field.val field.val
  have hi (alpha : ℝ) : Integrable (density alpha) rectangle :=
    (PhysicalChamberCoreDensity.mixed_convergence dim_ge bounds alpha 0 approx approx).2.1
  have hb : ∀ᵐ point ∂rectangle, ‖fiberHessian model height field field point - density 1 point‖ ≤
      (1 / 100 : ℝ) * density (-1) point :=
    ae_interior.mono fun point member => diagonal_error tube bounds model agrees est height gate field point member
  have limit := norm_integral_le_of_norm_le ((hi (-1)).const_mul (1 / 100 : ℝ)) hb
  rw [integral_sub integrable (hi 1), integral_const_mul, Real.norm_eq_abs] at limit
  apply limit.trans_lt
  change (1 / 100 : ℝ) * value dim center (-1) 0 field < _
  linarith only [energy_positive dim_ge tube bounds field hne]

end Cartan.PhysicalChamberEndpointEstimate
