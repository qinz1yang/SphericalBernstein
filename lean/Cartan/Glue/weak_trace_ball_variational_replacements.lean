import Cartan.Spec.weak_trace_ball_variational_replacements
import Cartan.Spec.weak_trace_replacement_localize
import Cartan.Spec.weak_trace_replacement_ball_coercivity
import Cartan.Spec.weak_trace_replacement_affine_dirichlet
import Cartan.Spec.weak_trace_replacement_residual_consistency
import Cartan.Spec.weak_trace_replacement_energy_error
import Cartan.Spec.weak_trace_replacement_l2_consequences

namespace Cartan.Glue

theorem weak_trace_ball_variational_replacements :
    Cartan.Spec.weak_trace_replacement_localize →
    Cartan.Spec.weak_trace_replacement_ball_coercivity →
    Cartan.Spec.weak_trace_replacement_affine_dirichlet →
    Cartan.Spec.weak_trace_replacement_residual_consistency →
    Cartan.Spec.weak_trace_replacement_energy_error →
    Cartan.Spec.weak_trace_replacement_l2_consequences →
    Cartan.Spec.weak_trace_ball_variational_replacements := by
  intro localize coercivity solve consistency estimate assemble dim dimGt coeff load value derivative
    center radius lower bound data radiusPos lowerPos inside small approx weak equation
  let domain := Metric.ball center radius
  have domainOpen : IsOpen domain := Metric.isOpen_ball
  have domainBounded : Bornology.IsBounded domain := Metric.isBounded_ball
  have dimPos : 0 < dim := by omega
  obtain ⟨valueMem, derivativeMem, weakGradient, limitEquation⟩ :=
    localize dim domain domainOpen (Metric.ball_subset_closedBall.trans inside) coeff load value
      derivative weak equation
  obtain ⟨constant, constantPos, coercive⟩ :=
    coercivity dim dimPos center radius lower bound radiusPos lowerPos small
  have controlled (index : ℕ) := coercive (data index) (approx.control index)
  choose values derivatives solutions traces using fun index : ℕ =>
    solve dim dimPos domain domainOpen domainBounded (data index) constant constantPos
      (controlled index) value derivative valueMem derivativeMem weakGradient
  obtain ⟨errors, nonnegative, vanishes, residualBound⟩ :=
    consistency dim domain domainOpen domainBounded coeff load value derivative lower bound data
      approx valueMem derivativeMem limitEquation
  have errorBound (index : ℕ) :=
    estimate dim dimPos domain domainOpen domainBounded (data index) constant (errors index)
      constantPos (nonnegative index) (controlled index) value derivative (values index)
      (derivatives index) valueMem derivativeMem weakGradient (solutions index) (traces index)
      (residualBound index)
  have tends : Filter.Tendsto (fun index => errors index / constant) Filter.atTop (nhds 0) := by
    simpa using vanishes.div_const constant
  obtain ⟨mass, massBound, pairLimit⟩ :=
    assemble dim domain values derivatives value derivative (fun index => errors index / constant)
      valueMem derivativeMem (fun index => (solutions index).valueMemLp)
      (fun index => (solutions index).derivativeMemLp) tends errorBound
  exact ⟨values, derivatives, mass, solutions, massBound, pairLimit⟩

end Cartan.Glue
