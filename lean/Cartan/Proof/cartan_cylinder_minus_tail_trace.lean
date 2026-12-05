import Cartan.Spec.cartan_cylinder_minus_tail_trace
import Cartan.Lib.CylinderCheckedLeftTail
import Cartan.Lib.CylinderCheckedRightTail

noncomputable section

open Set MeasureTheory Real

namespace Cartan.Proof

open CylinderChamberDensity MovingWindowForms

theorem cartan_cylinder_minus_tail_trace : Cartan.Spec.cartan_cylinder_minus_tail_trace := by
  intro moving param upper hp hu control tails test
  let start := log (leftCut upper)
  let finish := log 16
  let slice := sliceValue moving param (-1/256) test.val
  let integrand := density moving param (-1/256) test
  have hs (x : ℝ) : slice x = ∫ z in (0:ℝ)..(π/6), integrand (x,z) := slice_eq ..
  have hc : Continuous slice := by
    have eqn : slice = fun x => ∫ z in (0:ℝ)..(π/6), integrand (x,z) := funext hs
    rw [eqn]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun x z => integrand (x,z))
      (density_continuous hp control test) _ _
  have compact := (test_properties test).2.1
  obtain ⟨lower, lower_bound⟩ := compact.bddBelow_image (continuous_fst (X := ℝ) (Y := ℝ)).continuousOn
  obtain ⟨higher, upper_bound⟩ := compact.bddAbove_image (continuous_fst (X := ℝ) (Y := ℝ)).continuousOn
  let lo := min lower start - 1
  let hi := max higher finish + 1
  have lo_start : lo ≤ start := by dsimp [lo]; linarith [min_le_right lower start]
  have finish_hi : finish ≤ hi := by dsimp [hi]; linarith [le_max_right higher finish]
  have ordered : start ≤ finish := Real.log_le_log (CylinderTailWeight.cut_pos upper)
    ((CylinderTailWeight.cut_small upper).trans (by norm_num))
  have outside (x z : ℝ) (hx : x ≤ lo ∨ hi ≤ x) : (x,z) ∉ tsupport test.val := by
    intro member
    have memImage := mem_image_of_mem (f := Prod.fst) member
    rcases hx with hx | hx
    · have lb : lower ≤ x := lower_bound memImage
      dsimp [lo] at hx; linarith [min_le_left lower start]
    · have ub : x ≤ higher := upper_bound memImage
      dsimp [hi] at hx; linarith [le_max_left higher finish]
  have truncate : (∫ x in lo..hi, slice x) = ∫ x : ℝ, slice x := by
    rw [intervalIntegral.integral_of_le (lo_start.trans (ordered.trans finish_hi))]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have far : x ≤ lo ∨ hi ≤ x := by
      by_cases hlow : lo < x
      · exact Or.inr (le_of_not_ge fun h => hx ⟨hlow,h⟩)
      · exact Or.inl (le_of_not_gt hlow)
    rw [hs]
    simp only [show (fun z => integrand (x,z)) = (fun _ => (0:ℝ)) from
      funext fun z => density_zero (outside x z far), intervalIntegral.integral_zero]
  have left := CylinderCheckedLeftTail.left_integral hp hu control tails test lo_start
    (fun z => image_eq_zero_of_notMem_tsupport (outside lo z (Or.inl le_rfl)))
  have right : 0 ≤ ∫ x in finish..hi, slice x := intervalIntegral.integral_nonneg finish_hi
    (fun x hx => CylinderCheckedRightTail.slice_nonneg hp control tails test hx.1)
  have first := intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable lo start)
    (hc.intervalIntegrable start finish) (μ := volume)
  have second := intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable lo finish)
    (hc.intervalIntegrable finish hi) (μ := volume)
  rw [normalization]
  change (∫ x in start..finish, slice x) - _ ≤ ∫ x : ℝ, slice x
  change -(tailExponent upper / 4) * timeWeight param start * _ ≤ ∫ x in lo..start, slice x at left
  linarith only [first, second, truncate, left, right]

end Cartan.Proof
