import Cartan.Defs

noncomputable section

open Filter
open scoped Topology ContDiff

namespace Cartan.CylinderInteriorPartialJets

variable {Space : Type*} [NormedAddCommGroup Space] [NormedSpace ℝ Space]

theorem axis_regular {order : ℕ∞ω} {point : ℝ × ℝ} {field : Field Space}
    (axis : Fin 2) (regular : ContDiffAt ℝ (order + 1) (Function.uncurry field) point) :
    ContDiffAt ℝ order (Function.uncurry (derivAxis axis field)) point := by
  have firstOrder : ContDiffAt ℝ 1 (Function.uncurry field) point := regular.of_le (by
    simpa using add_le_add_right (show (0 : ℕ∞ω) ≤ order from bot_le) 1)
  have nearby := firstOrder.eventually (by norm_num)
  by_cases first : axis = 0
  · have smooth := regular.fderiv_right_succ.clm_apply (contDiffAt_const (c := ((1,0) : ℝ × ℝ)))
    apply smooth.congr_of_eventuallyEq
    filter_upwards [nearby] with pos hp
    have line := (hasDerivAt_id pos.1).prodMk (hasDerivAt_const pos.1 pos.2)
    have along := (hp.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt pos.1 line
    simpa [Function.uncurry, derivAxis, first, Function.comp_def] using along.deriv
  · have smooth := regular.fderiv_right_succ.clm_apply (contDiffAt_const (c := ((0,1) : ℝ × ℝ)))
    apply smooth.congr_of_eventuallyEq
    filter_upwards [nearby] with pos hp
    have line := (hasDerivAt_const pos.2 pos.1).prodMk (hasDerivAt_id pos.2)
    have along := (hp.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt pos.2 line
    simpa [Function.uncurry, derivAxis, first, Function.comp_def] using along.deriv

end Cartan.CylinderInteriorPartialJets
