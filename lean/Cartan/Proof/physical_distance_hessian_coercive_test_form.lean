import Cartan.Spec.physical_distance_hessian_coercive_test_form
import Cartan.Lib.PhysicalMixedGraphAreaRate
import Cartan.Lib.PhysicalSignedChamberGram

noncomputable section

open MeasureTheory
open scoped Topology

namespace Cartan.Proof

open PhysicalChamberForms PhysicalTrialQuadrature PhysicalDistanceHomotopy PhysicalDistanceMassForms
open PhysicalSignedChamberIndex PhysicalChamberEndpointEstimate PhysicalEndpointSecondVariation
open PhysicalSignedMassPairing PhysicalHessianEnergyCore

variable {dim : ℕ} {center : PhysicalCenter} {normal : Vec (dim + 6) → Vec (dim + 6)}

private theorem coercive_mass_agreement (left right : Test dim center) :
    PhysicalDistanceSchauder.massPair dim center left.val right.val = massPair left right := by
  simp only [PhysicalDistanceSchauder.massPair, massPair, weightedIntegral, mul_assoc]

private theorem coercive_density_estimate {kinetic mass potential hessian : ℝ}
    (kinetic_nonneg : 0 ≤ kinetic) (mass_nonneg : 0 ≤ mass)
    (potential_nonneg : 0 ≤ potential) (potential_bound : potential ≤ 4393)
    (error : |hessian - (kinetic - potential * mass)| ≤ (1 / 100) * (kinetic + potential * mass)) :
    (1 / 2) * (kinetic + mass) ≤ hessian + 5000 * mass ∧
      hessian + 5000 * mass ≤ 5000 * (kinetic + mass) := by
  obtain ⟨below, above⟩ := abs_le.mp error
  have lower := mul_nonneg potential_nonneg mass_nonneg
  have upper := mul_le_mul_of_nonneg_right potential_bound mass_nonneg
  constructor <;> linarith only [below, above, lower, upper, kinetic_nonneg, mass_nonneg]

private theorem coercive_chamber_estimate [NeZero dim] (tube : PhysicalSignedTube.SignedTube dim center normal)
    (bounds : ChamberBounds dim center) (model : FiberModel dim) (agrees : ModelAgrees model center)
    (estimates : HasFiberEstimates (dim + 4)) (height : Test dim center)
    (gate : Gate dim center height.val (1 / 2000)) (test : Test dim center) {point : ℝ × ℝ}
    (inside : point ∈ chamber) :
    let raw := restrictHeight dim center test
    let energy := pair dim center 0 (-1) raw raw point
    let field := restrict dim center test
    let shifted := fiberHessian model height field field point + 5000 * massIntegrand test test point
    (1 / 2) * energy ≤ shifted ∧ shifted ≤ 5000 * energy := by
  let raw := restrictHeight dim center test
  let field := restrict dim center test
  let geom := geometry dim center point.1 point.2
  let kinetic := geom.density * quadratic geom.metric⁻¹ (jet raw point)
  let mass := massIntegrand test test point
  have germ : field.val =ᶠ[𝓝 point] raw := restrict_germ test inside
  have evalRaw (coeff offset : ℝ) : pair dim center coeff offset raw raw point =
      kinetic - (coeff * geom.potential + offset) * mass := by
    dsimp only [kinetic, geom, mass, massIntegrand, pair, quadratic, raw]
    ring
  have evalField (coeff offset : ℝ) : pair dim center coeff offset field.val field.val point =
      kinetic - (coeff * geom.potential + offset) * mass := by
    rw [← evalRaw]
    simp only [pair, PhysicalTrialCoreFunctions.equal_jet germ, germ.self_of_nhds]
  have error := diagonal_error tube bounds model agrees estimates height gate field point inside
  rw [evalField, evalField] at error
  simp only [one_mul, add_zero, neg_mul, sub_neg_eq_add] at error
  have weight_nonneg := (density_positive bounds inside).le
  have kinetic_nonneg : 0 ≤ kinetic := mul_nonneg weight_nonneg
    (((agrees _ _ inside).2.2.1 (jet raw point)) ▸ sq_nonneg _)
  have mass_nonneg : 0 ≤ mass := mul_nonneg weight_nonneg (mul_self_nonneg _)
  obtain ⟨potential_min, potential_max, _⟩ := bounds.curvature _ _ inside
  have estimate := coercive_density_estimate kinetic_nonneg mass_nonneg
    ((Nat.cast_nonneg _).trans potential_min) (potential_max.trans (by split <;> norm_num)) error
  change (1 / 2) * pair dim center 0 (-1) raw raw point ≤ _ ∧
    _ ≤ 5000 * pair dim center 0 (-1) raw raw point
  rw [evalRaw]
  simpa only [zero_mul, zero_add, neg_one_mul, sub_neg_eq_add] using estimate

private theorem coercive_integral_estimate [NeZero dim] (dim_ge : 2 ≤ dim)
    (tube : PhysicalSignedTube.SignedTube dim center normal) (bounds : ChamberBounds dim center)
    (model : FiberModel dim) (agrees : ModelAgrees model center) (estimates : HasFiberEstimates (dim + 4))
    (height : Test dim center) (gate : Gate dim center height.val (1 / 2000)) (test : Test dim center)
    (finite : Integrable (fiberHessian model height (restrict dim center test) (restrict dim center test)) rectangle) :
    let field := restrict dim center test
    let shifted := calibration dim * integral (fiberHessian model height field field) + 5000 * massPair test test
    (1 / 2) * energySq test ≤ shifted ∧ shifted ≤ 5000 * energySq test := by
  let raw := restrictHeight dim center test
  let energy := pair dim center 0 (-1) raw raw
  let mass := massIntegrand test test
  let hessian := fiberHessian model height (restrict dim center test) (restrict dim center test)
  have energy_integrable : Integrable energy rectangle :=
    PhysicalSignedChamberGram.signed_integrable dim_ge tube bounds 0 (-1) test test
  have mass_integrable' : Integrable mass rectangle := mass_integrable dim_ge tube bounds test test
  change Integrable hessian rectangle at finite
  have energy_eq : energySq test = calibration dim * integral energy := by
    rw [energySq, coercive_mass_agreement]
    simpa only [PhysicalSignedChamberGram.signedValue, zero_mul, sub_zero, neg_one_mul, sub_neg_eq_add] using
      PhysicalSignedChamberGram.signed_integral dim_ge tube bounds 0 (-1) test
  have integrable_shift : Integrable (fun point => hessian point + 5000 * mass point) rectangle :=
    finite.add (mass_integrable'.const_mul 5000)
  have pointwise := fun point inside => coercive_chamber_estimate tube bounds model agrees estimates height gate test
    (point := point) inside
  have lower := integral_mono_ae (energy_integrable.const_mul (1 / 2 : ℝ)) integrable_shift
    (ae_interior.mono fun point inside => (pointwise point inside).1)
  have upper := integral_mono_ae integrable_shift (energy_integrable.const_mul (5000 : ℝ))
    (ae_interior.mono fun point inside => (pointwise point inside).2)
  simp only [integral_add finite (mass_integrable'.const_mul (5000 : ℝ)), integral_const_mul] at lower upper
  change (1 / 2) * energySq test ≤ calibration dim * integral hessian + 5000 * massPair test test ∧
    calibration dim * integral hessian + 5000 * massPair test test ≤ 5000 * energySq test
  rw [energy_eq, mass_integral dim_ge tube bounds]
  change (1 / 2) * (calibration dim * integral energy) ≤ calibration dim * integral hessian +
    5000 * (calibration dim * integral mass) ∧ calibration dim * integral hessian +
      5000 * (calibration dim * integral mass) ≤ 5000 * (calibration dim * integral energy)
  unfold PhysicalTrialQuadrature.integral
  constructor
  · linarith only [mul_le_mul_of_nonneg_left lower (calibration_pos dim).le]
  · linarith only [mul_le_mul_of_nonneg_left upper (calibration_pos dim).le]

theorem physical_distance_hessian_coercive_test_form : Cartan.Spec.physical_distance_hessian_coercive_test_form := by
  intro dim center normal small tube bounds height signed tightened _
  let _ : NeZero dim := ⟨by omega⟩
  have dim_ge : 2 ≤ dim := by omega
  let base : Test dim center := ⟨height, signed⟩
  have gate : Gate dim center base.val (1 / 2000) :=
    ⟨fun point member => (tightened.1 point member).trans (by norm_num),
      fun beta label member => (tightened.2 beta label member).trans (by norm_num)⟩
  obtain ⟨model, agrees⟩ := cartan_physical_distance_fiber_coordinates dim center normal small tube bounds
  have estimates := cartan_parallel_area_gated_fiber_estimates (dim + 4) (by omega)
  have rate := PhysicalMixedGraphAreaRate.endpoint_variation dim_ge tube bounds model agrees base gate
  have finite (left right : Fields dim center) : Integrable (fiberHessian model base left right) rectangle := by
    obtain ⟨direction, dirEq⟩ := left.property
    obtain ⟨test, testEq⟩ := right.property
    rw [← show restrict dim center direction = left from Subtype.ext dirEq,
      ← show restrict dim center test = right from Subtype.ext testEq]
    exact (rate direction test).1
  let endpoint := integralForm tube model base finite
  let pull := restrict dim center
  let shifted : PhysicalHessianEnergyCore.Form (Test dim center) := calibration dim • endpoint.compl₁₂ pull pull +
    (5000 : ℝ) • massForm dim_ge tube bounds
  have eval (left right : Test dim center) : shifted left right =
      calibration dim * endpoint (pull left) (pull right) + 5000 * massPair left right := rfl
  refine ⟨5000, by norm_num, shifted, ?_, ⟨1 / 2, 5000, by norm_num, by norm_num, ?_⟩, ?_⟩
  · intro left right
    have symmetric := integralForm_symmetric tube model bounds agrees base gate finite
    rw [eval, eval, symmetric.eq (pull left) (pull right), mass_comm left right]
  · intro test
    rw [eval]
    exact coercive_integral_estimate dim_ge tube bounds model agrees estimates base gate test (rate test test).1
  · intro direction test
    rw [eval, coercive_mass_agreement, add_sub_cancel_right]
    exact (rate direction test).2

end Cartan.Proof
