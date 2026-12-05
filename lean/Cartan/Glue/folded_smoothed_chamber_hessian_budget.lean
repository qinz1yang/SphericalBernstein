import Cartan.Spec.folded_smoothed_chamber_hessian_budget
import Cartan.Spec.folded_prepared_slice_hessian_coefficients
import Cartan.Spec.folded_chamber_contact_fiber_identity
import Cartan.Spec.folded_chamber_zero_fiber_hessian
import Cartan.Spec.folded_chamber_signed_form_transfer
import Cartan.Spec.folded_chamber_scaled_fiber_budget
import Cartan.Spec.folded_chamber_fiber_budget_integration

namespace Cartan.Glue

theorem folded_smoothed_chamber_hessian_budget :
    Cartan.Spec.folded_prepared_slice_hessian_coefficients →
    Cartan.Spec.folded_chamber_contact_fiber_identity →
    Cartan.Spec.folded_chamber_zero_fiber_hessian →
    Cartan.Spec.folded_chamber_signed_form_transfer →
    Cartan.Spec.folded_chamber_scaled_fiber_budget →
    Cartan.Spec.folded_chamber_fiber_budget_integration →
    Cartan.Spec.folded_smoothed_chamber_hessian_budget := by
  intro prepare factor zeroFormula transfer fiberBound integrate moving dim dimension
  let param := SharpContinuation.parameter dim
  have positive : 0 < param := by
    have size : (8 : ℝ) ≤ (dim : ℝ) := by exact_mod_cast dimension
    dsimp [param, SharpContinuation.parameter]
    exact div_pos (by norm_num) (by linarith)
  dsimp only
  intro signed tube cylinder
  obtain ⟨tolerance, tolerancePos, center⟩ := transfer zeroFormula moving param positive cylinder signed
  obtain ⟨cutoff, cutoffPos, atCutoff⟩ := prepare moving dim dimension tube cylinder tolerance tolerancePos
  refine ⟨cutoff, cutoffPos, ?_⟩
  intro rows force ready
  obtain ⟨referenceRegular, regular, close, budget⟩ := atCutoff rows force ready
  let sectionMap := Folded.roundSection moving rows
  have density := factor param (Folded.sectionSlice sectionMap) positive regular
  exact ⟨center sectionMap referenceRegular regular close density,
    integrate fiberBound param sectionMap positive regular density budget⟩

end Cartan.Glue
