import Cartan.Spec.folded_sharp_binding_barrier
import Cartan.Spec.folded_binding_prepared_barrier_drop
import Cartan.Spec.folded_binding_solution_contact_residual
import Cartan.Spec.folded_binding_closed_gate_height_decay
import Cartan.Spec.folded_binding_signed_contact_order
import Cartan.Spec.folded_binding_scalar_quotient_comparison

namespace Cartan.Glue

theorem folded_sharp_binding_barrier :
    Cartan.Spec.folded_binding_prepared_barrier_drop →
    Cartan.Spec.folded_binding_solution_contact_residual →
    Cartan.Spec.folded_binding_closed_gate_height_decay →
    Cartan.Spec.folded_binding_signed_contact_order →
    Cartan.Spec.folded_binding_scalar_quotient_comparison →
    Cartan.Spec.folded_sharp_binding_barrier := by
  intro transfer forcing decay order compare moving dim dimBound param compact tube cylinder
  have fine := (((transfer moving dim dimBound tube cylinder).and
    (forcing moving dim dimBound compact tube cylinder)).and
    (decay moving dim dimBound tube)).and (order moving dim dimBound tube)
  obtain ⟨cutoff, positive, ready⟩ := fine
  refine ⟨cutoff, positive, ?_⟩
  intro rows force prepared sectionMap small time timeRange map height solution gate
  obtain ⟨⟨⟨drop, residual⟩, vanishes⟩, contactOrder⟩ := ready rows force prepared
  refine compare height solution.continuousHeight solution.odd gate.1
    (vanishes time timeRange map height solution gate) ?_
  intro sign amp logq label contact ampBound
  by_contra! above
  let eps : ℝ := (3 / 4) * (amp - 2 / 2 ^ 30) / 2
  have epsPos : 0 < eps := by dsimp [eps]; linarith
  obtain ⟨angle, openAngle, _, comparison⟩ :=
    contactOrder time timeRange map height solution gate sign amp logq label contact ampBound eps epsPos
  have residualBound := abs_le.mp
    (residual small time timeRange map height solution gate logq angle contact.2.2.1.le openAngle)
  have ampPos := contact.2.1
  rcases (show sign = -1 ∨ sign = 1 from by simpa using contact.1) with neg | pos
  · subst sign
    have barrier := drop logq angle (-amp) contact.2.2.1.le openAngle (by
      rw [abs_neg, abs_of_pos ampPos]
      exact ampBound)
    rw [neg_one_mul, neg_one_mul] at comparison
    have decrease := (mul_le_mul_iff_left₀ ampPos).mp (show
        ((3 / 4) * amp) * amp ≤ Cartan.FoldedBindingBarrierComparison.increment dim
          (Cartan.Folded.roundSection moving rows)
          (fun _ angle => -amp * Cartan.FoldedBindingBarrierComparison.shape angle) logq angle * amp by
      nlinarith only [barrier])
    dsimp [eps] at comparison
    linarith only [decrease, residualBound.2, comparison, above]
  · subst sign
    have barrier := drop logq angle amp contact.2.2.1.le openAngle (by rwa [abs_of_pos ampPos])
    rw [one_mul, one_mul] at comparison
    have decrease := (mul_le_mul_iff_left₀ ampPos).mp (show
        Cartan.FoldedBindingBarrierComparison.increment dim
          (Cartan.Folded.roundSection moving rows)
          (fun _ angle => amp * Cartan.FoldedBindingBarrierComparison.shape angle) logq angle * amp ≤
          (-(3 / 4) * amp) * amp by nlinarith only [barrier])
    dsimp [eps] at comparison
    linarith only [decrease, residualBound.1, comparison, above]

end Cartan.Glue
