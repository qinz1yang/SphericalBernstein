import Cartan.Spec.finite_ball_chart_holder_extension
import Cartan.Lib.BallChartCompactCoordinates
import Cartan.Lib.UniformBallJetPullback

noncomputable section

namespace Cartan.Proof

open Metric Set EllipticRegularity UniformFirstHolderFamilies

theorem finite_ball_chart_holder_extension : Cartan.Spec.finite_ball_chart_holder_extension := by
  classical
  intro dim amb count carrier charts compact covered exponent constant positive atMostOne nonneg
  obtain ⟨weight, coord, weightProps, coordProps, sumOne, agrees⟩ :=
    BallChartCompactCoordinates.exists_weights_coordinates charts compact covered
  let Heights := {height : Vec amb → ℝ // ∀ index,
    HolderJetBound (ball 0 1) 1 exponent constant (height ∘ (charts index).param)}
  let piece (index : Fin count) (height : Heights) (point : Vec amb) :=
    weight index point * height.val ((charts index).param (coord index point))
  have controls (index) : FirstOrder exponent (piece index) := by
    have weightControl := FirstOrder.fixed (Index := Heights) positive.le atMostOne
      (weightProps index).1 (weightProps index).2
    have pull := UniformBallJetPullback.pullback positive.le atMostOne nonneg
      (fun height : Heights => height.property index) (coordProps index).1
      (coordProps index).2.1 (coordProps index).2.2
    exact weightControl.mul pull
  obtain ⟨bound, boundNonneg, jet⟩ := UniformBallJetPullback.uniform_jet_bound
    (FirstOrder.finite_sum Finset.univ piece controls)
  refine ⟨bound, boundNonneg, ?_⟩
  intro height localBounds
  let label : Heights := ⟨height, localBounds⟩
  refine ⟨fun point => ∑ index, piece index label point, ?_, jet label⟩
  intro point member
  calc
    ∑ index, piece index label point = ∑ index, weight index point * height point := by
      refine Finset.sum_congr rfl fun index _ => ?_
      by_cases zero : weight index point = 0
      · simp [piece, zero]
      · simp [piece, label, agrees index point member zero]
    _ = height point := by rw [← Finset.sum_mul, sumOne point member, one_mul]

end Cartan.Proof
