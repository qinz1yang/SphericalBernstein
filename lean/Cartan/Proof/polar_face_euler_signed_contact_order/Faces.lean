import Cartan.Lib.AxialFocalWeightedEuler
import Cartan.Lib.FocalEulerJetCalculus
import Cartan.Proof.folded_binding_open_euler_order.Basic

noncomputable section

open Function

namespace Cartan.PolarFaceContactOrder

open AxialFocalWeightedEuler (EvenAxes)
open BindingOpenEuler (Plane Hess radial angular)
open FoldedContactFrameCalculus (axisVector partial_eq)

private theorem second_coordinate {field : Plane → ℝ} {point : Plane}
    (smooth : ContDiffAt ℝ 2 field point) (outer inner : Fin 2) :
    derivAxis outer (derivAxis inner (curry field)) point.1 point.2 =
      Hess field point (axisVector outer) (axisVector inner) := by
  have original : ContDiffAt ℝ 2 (uncurry (curry field)) point := smooth
  have regular := CylinderInteriorPartialJets.axis_regular (order := 1) inner original
  have germ := PhysicalChamberJets.axis_germ original (by decide) inner
  rw [partial_eq (regular.differentiableAt one_ne_zero), germ.fderiv_eq]
  exact FocalEulerJetCalculus.partial_second smooth _ _

private theorem derivative_even {field : ℝ → ℝ} (even : ∀ arg, field (-arg) = field arg) :
    deriv field 0 = 0 := by
  have equal := congrArg (fun test : ℝ → ℝ => deriv test 0) (funext even)
  change deriv (fun arg => field (-arg)) 0 = deriv field 0 at equal
  rw [deriv_comp_neg, neg_zero] at equal
  linarith

theorem radial_mixed {field : Plane → ℝ} {point : Plane} (smooth : ContDiffAt ℝ 2 field point)
    (even : EvenAxes field) (wall : point.1 = 0) : Hess field point radial angular = 0 := by
  rw [← second_coordinate smooth 0 1]
  change deriv (fun first => deriv (fun second => field (first, second)) point.2) point.1 = 0
  rw [wall]
  apply derivative_even
  intro first
  exact congrArg (fun test : ℝ → ℝ => deriv test point.2) (funext (even.1 first))

theorem angular_mixed {field : Plane → ℝ} {point : Plane} (smooth : ContDiffAt ℝ 2 field point)
    (even : EvenAxes field) (wall : point.2 = 0) : Hess field point angular radial = 0 := by
  rw [← second_coordinate smooth 1 0]
  change deriv (fun second => deriv (fun first => field (first, second)) point.1) point.2 = 0
  rw [wall]
  apply derivative_even
  intro second
  exact congrArg (fun test : ℝ → ℝ => deriv test point.1) (funext fun first => even.2 first second)

end Cartan.PolarFaceContactOrder
