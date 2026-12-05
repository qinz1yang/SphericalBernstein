import Cartan.Lib.ClampedSplineExtension
import Cartan.Lib.PowerHingeSmoothing

namespace Cartan.ClampedSplineSmoothing

open Set SplineKnotContribution ClampedSplineExtension RelativeSixJetApproximation

noncomputable section

private abbrev knots := clampedKnot 512

private theorem extension_step (count index : ℕ) (hc : count < 511) :
    extension (count + 1) 13 index = fun x => extension count 13 index x +
      coefficient knots (count + 14) 13 index * PowerHingeSmoothing.hinge (x - knots (count + 14)) := by
  funext x
  by_cases hx : knots (count + 14) ≤ x
  · have old : selected count x = count + 13 := selected_tail count
      ((ClampedKnotGeometry.monotone (show count + 13 ≤ count + 14 by omega)).trans hx)
    have new : selected (count + 1) x = count + 14 := ite_eq_left hx
    have jump := branch_sub ClampedKnotGeometry.monotone (show 0 < count + 14 by omega)
      (ClampedKnotGeometry.simple (by omega) (by omega)) 13 index x
    rw [show count + 14 - 1 = count + 13 by omega] at jump
    simp only [extension, old, new, PowerHingeSmoothing.hinge, ite_eq_left (sub_nonneg.mpr hx)]
    exact eq_add_of_sub_eq' jump
  · have same : selected (count + 1) x = selected count x := ite_eq_right hx
    simp only [extension, same, PowerHingeSmoothing.hinge, ite_eq_right (mt sub_nonneg.mp hx), mul_zero, add_zero]

theorem extension_approximable (count index : ℕ) (hc : count ≤ 511) :
    Approximable (knots 14 / 2) (1 - knots 14 / 2) (extension count 13 index) := by
  induction count with
  | zero => exact of_smooth (branch_smooth knots 13 13 index)
  | succ count ih =>
    rw [extension_step count index (by omega)]
    have hc := ClampedKnotGeometry.caps (index := count + 14) (by omega) (by omega)
    exact add (ih (by omega)) (const_mul _ (PowerHingeSmoothing.approximable hc.1 hc.2))

end

end Cartan.ClampedSplineSmoothing
