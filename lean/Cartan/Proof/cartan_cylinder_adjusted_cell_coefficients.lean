import Cartan.Spec.cartan_cylinder_adjusted_cell_coefficients
import Cartan.Proof.cartan_cylinder_adjusted_cell_coefficients.Flux
import Cartan.Proof.cartan_cylinder_adjusted_cell_coefficients.Transport

noncomputable section

namespace Cartan.Proof

open UnitCellCoefficientRegularity AdjustedCellCoefficients CylinderCellPullback
  CylinderFluxInterpolation CylinderMassTransport

set_option maxHeartbeats 1600000 in
theorem cartan_cylinder_adjusted_cell_coefficients : Cartan.Spec.cartan_cylinder_adjusted_cell_coefficients := by
  intro moving param ref upper flux nonnegParam nonnegRef control cell
  let shift : ℝ := -1/256
  let density (point : ℝ × ℝ) (velocity : Coords 2) (value : ℝ) :=
    let radial := gridX upper cell.row point.1
    bare ref upper cell.row point.1 * stepZ * rho cell.col point.2 / cell.weight point.1 point.2 *
      (shiftedForm moving param shift radial (gridZ cell.col point.2)).eval
        ![timeRate param radial * (velocity 0 / width upper - transport param ref radial * value),
          velocity 1 / stepZ] value
  have factor : Regular (fun point => bare ref upper cell.row point.1 * stepZ * rho cell.col point.2 /
      cell.weight point.1 point.2) := by
    simpa only [mul_div_assoc] using ((regularBare nonnegRef upper cell).mul
      (Regular.of_continuous (continuous_const (y := stepZ)))).mul (regularRhoQuotient cell)
  have samples (velocity : Coords 2) (value : ℝ) : Regular (fun point => density point velocity value) :=
    factor.mul (regularTransportedEval upper nonnegParam nonnegRef control cell velocity value)
  let unadjusted := cylinderCellForm moving param ref upper shift flux false cell
  have base : CellSchurMoments.regularCoefficients unadjusted := regularFormOf (density := density) samples
  obtain ⟨drift, divergence⟩ := regularFlux param ref upper nonnegRef flux cell
  refine ⟨base.1, fun axis => ?_, ?_⟩
  · have linear : Regular (fun point => (unadjusted point.1 point.2).linear axis) := base.2.1 axis
    exact linear.sub (drift axis)
  · have potential : Regular (fun point => (unadjusted point.1 point.2).potential) := base.2.2
    exact potential.add divergence

end Cartan.Proof
