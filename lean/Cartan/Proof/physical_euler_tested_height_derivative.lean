import Cartan.Spec.physical_euler_tested_height_derivative
import Cartan.Lib.PhysicalEulerTestMass

noncomputable section

open Filter
open scoped Topology

namespace Cartan.Proof

open PhysicalDistanceHomotopy PhysicalDistanceSchauder

theorem physical_euler_tested_height_derivative : Cartan.Spec.physical_euler_tested_height_derivative := by
  intro dim center normal dimension tube bounds time height strong target residual differentiable tested
  intro direction test signedTest
  obtain ⟨mass, mass_eq⟩ := PhysicalEulerTestMass.exists_test_mass_functional dimension tube bounds target signedTest
  let line : ℝ → ℝ × strong.Carrier := fun step => (time, step • direction)
  have line_zero : line 0 = (time, 0) := by simp [line]
  have lineDeriv : HasDerivAt line (0, direction) 0 := by
    simpa only [line, id_eq, one_smul] using
      (hasDerivAt_const (0 : ℝ) time).prodMk ((hasDerivAt_id (0 : ℝ)).smul_const direction)
  have tends : Tendsto line (𝓝 0) (𝓝 (time, 0)) := by
    simpa only [line_zero] using lineDeriv.continuousAt.tendsto
  have residualDeriv := differentiable.hasFDerivAt.comp_hasDerivAt_of_eq 0 lineDeriv line_zero.symm
  have massDeriv : HasDerivAt (fun step => mass (residual (line step)))
      (mass (fderiv ℝ residual (time, 0) (0, direction))) 0 :=
    mass.hasFDerivAt.comp_hasDerivAt 0 residualDeriv
  change HasDerivAt _ (massPair dim center (target.rep (fderiv ℝ residual (time, 0) (0, direction))) test) 0
  rw [← mass_eq]
  apply (massDeriv.add_const ((1 - time) * firstArea dim center 0 test)).congr_of_eventuallyEq
  filter_upwards [tends.eventually tested] with step represented
  change RepresentsEulerValue dim center time (height + strong.rep (step • direction))
    (target.rep (residual (line step))) at represented
  change firstArea dim center (height + step • strong.rep direction) test =
    mass (residual (line step)) + (1 - time) * firstArea dim center 0 test
  rw [mass_eq]
  simpa only [firstArea, map_smul] using (represented test signedTest).deriv

end Cartan.Proof
