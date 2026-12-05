import Cartan.Spec.physical_schauder_gram_slope_positivity
import Cartan.Lib.RaySlopeGramCoordinates
import Cartan.Lib.SchauderSlopeAreaHessian

noncomputable section

open scoped InnerProductSpace

namespace Cartan.Proof

theorem physical_schauder_gram_slope_positivity : Cartan.Spec.physical_schauder_gram_slope_positivity := by
  intro dim amb chart normal time jet rank
  let horizontal := fderiv ℝ (fun point => Round.normalPoint (chart point) (normal (chart point)) jet.2.1) jet.1
  let velocity := Round.normalDirection (chart jet.1) (normal (chart jet.1)) jet.2.1
  obtain ⟨weight, speed, offset, metric, weight_pos, speed_pos, positive, coordinates⟩ :=
    RaySlopeGramCoordinates.area_coordinates horizontal velocity rank
  let correction := (1 - time) • gradient (fun slope => PhysicalSchauderAtlas.density chart normal
    (jet.1, 0, slope)) 0
  let density := fun slope : Vec dim => weight * Real.sqrt (1 +
    ⟪offset + speed • slope, Matrix.toEuclideanCLM (𝕜 := ℝ) metric (offset + speed • slope)⟫_ℝ)
  have density_eq : (fun slope => PhysicalSchauderAtlas.density chart normal (jet.1, jet.2.1, slope)) =
      density := funext coordinates
  let coeff := fderiv ℝ (fun slope => gradient density slope - correction) jet.2.2
  have coeff_eq : DivergenceJets.slopeDerivative (PhysicalSchauderAtlas.flux chart normal time) jet = coeff := by
    change fderiv ℝ (fun slope => gradient (fun arg => PhysicalSchauderAtlas.density chart normal
      (jet.1, jet.2.1, arg)) slope - correction) jet.2.2 = coeff
    rw [density_eq]
  dsimp only
  rw [coeff_eq]
  exact SchauderSlopeAreaHessian.positive_slope_hessian weight speed offset metric weight_pos speed_pos
    positive jet.2.2 correction

end Cartan.Proof
