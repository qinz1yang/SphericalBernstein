import Cartan.Lib.AxialFocalWeightedEuler
import Cartan.Lib.FocalEulerJetCalculus
import Cartan.Proof.folded_binding_open_euler_order.Basic

noncomputable section

open Filter Function Topology

namespace Cartan.PolarFaceContactOrder

open AxialFocalWeightedEuler (Density slope momentum)
open BindingOpenEuler (Plane Jet Hess radial angular vertical firstJet slopeRow)
open FoldedContactFrameCalculus (axisVector partial_eq)

theorem slope_eq_jet {field : Plane → ℝ} {point : Plane} (diff : DifferentiableAt ℝ field point) :
    slope field point = (firstJet field point).2.2 :=
  Prod.ext (partial_eq (field := curry field) (site := point) diff 0)
    (partial_eq (field := curry field) (site := point) diff 1)

def component (density : Density) (field : Plane → ℝ) (index : Fin 2) (point : Plane) : ℝ :=
  let value := momentum density point (field point) (slope field point)
  if index = 0 then value.1 else value.2

def rate (density : Density) (field : Plane → ℝ) (index : Fin 2) (point : Plane) :=
  derivAxis index (curry (component density field index)) point.1 point.2

private theorem component_eq {density : Density} {field : Plane → ℝ} {point : Plane}
    (diff : DifferentiableAt ℝ field point) (joint : DifferentiableAt ℝ density (firstJet field point))
    (index : Fin 2) : component density field index point = FocalEulerJetCalculus.flux density field index point := by
  unfold component
  rw [slope_eq_jet diff]
  let speed := (firstJet field point).2.2
  fin_cases index
  · exact (joint.hasFDerivAt.comp_hasDerivAt speed.1 ((hasDerivAt_const speed.1 point).prodMk
      ((hasDerivAt_const speed.1 (field point)).prodMk ((hasDerivAt_id' speed.1).prodMk (hasDerivAt_const speed.1 speed.2))))).deriv
  · exact (joint.hasFDerivAt.comp_hasDerivAt speed.2 ((hasDerivAt_const speed.2 point).prodMk
      ((hasDerivAt_const speed.2 (field point)).prodMk ((hasDerivAt_const speed.2 speed.1).prodMk (hasDerivAt_id' speed.2))))).deriv

theorem rate_eq {density : Density} {field : Plane → ℝ} {point : Plane}
    (smooth : ContDiffAt ℝ 2 field point) (joint : ContDiffAt ℝ 2 density (firstJet field point)) (index : Fin 2) :
    rate density field index point = Hess density (firstJet field point)
      (axisVector index, fderiv ℝ field point (axisVector index), slopeRow field point (axisVector index))
      (vertical (axisVector index)) := by
  have germ : component density field index =ᶠ[𝓝 point] FocalEulerJetCalculus.flux density field index := by
    filter_upwards [smooth.eventually (by decide),
      (FocalEulerJetCalculus.jet_smooth smooth).continuousAt.tendsto (joint.eventually (by decide))] with pos hf hd
    change ContDiffAt ℝ 2 density (firstJet field pos) at hd
    exact component_eq (hf.differentiableAt (by decide)) (hd.differentiableAt (by decide)) index
  have diff := ((FocalEulerJetCalculus.flux_smooth smooth joint index).differentiableAt one_ne_zero).congr_of_eventuallyEq germ
  calc
    rate density field index point = fderiv ℝ (component density field index) point (axisVector index) :=
      partial_eq (field := curry (component density field index)) (site := point) diff index
    _ = FocalEulerJetCalculus.partialAt (FocalEulerJetCalculus.flux density field index) (axisVector index) point :=
      congrArg (fun linear : Plane →L[ℝ] ℝ => linear (axisVector index)) germ.fderiv_eq
    _ = _ := by
      rw [FocalEulerJetCalculus.flux_rate smooth joint]
      simp only [FocalEulerJetCalculus.partial_second smooth]
      exact FocalEulerJetCalculus.partial_second joint _ _

end Cartan.PolarFaceContactOrder
