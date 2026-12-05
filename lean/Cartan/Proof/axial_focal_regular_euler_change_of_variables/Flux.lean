import Cartan.Lib.AxialFocalWeightedEuler
import Cartan.Lib.FoldedCofactorSpatialCalculus

noncomputable section

namespace Cartan.AxialEulerChange

open AxialFocalWeightedEuler

abbrev Jet := Plane × ℝ × Plane

def graphFlux (density : Density) (field : Plane → ℝ) (pos : Plane) : Plane :=
  momentum density pos (field pos) (slope field pos)

private theorem momentum_smooth {density : Density} {jet : Jet} (regular : ContDiffAt ℝ 2 density jet) :
    ContDiffAt ℝ 1 (fun arg : Jet => momentum density arg.1 arg.2.1 arg.2.2) jet := by
  apply ContDiffAt.prodMk
  · have joint : ContDiffAt ℝ (1 + 1) (Function.uncurry (fun (arg : Jet) (vel : ℝ) =>
        density (arg.1, arg.2.1, vel, arg.2.2.2))) (jet, jet.2.2.1) :=
      regular.comp (f := fun pair : Jet × ℝ => (pair.1.1, pair.1.2.1, pair.2, pair.1.2.2.2)) _ (by fun_prop)
    simpa only [fderiv_apply_one_eq_deriv] using
      (joint.fderiv_succ (g := fun arg : Jet => arg.2.2.1) (by fun_prop)).clm_apply
        (contDiffAt_const (c := (1 : ℝ)))
  · have joint : ContDiffAt ℝ (1 + 1) (Function.uncurry (fun (arg : Jet) (vel : ℝ) =>
        density (arg.1, arg.2.1, arg.2.2.1, vel))) (jet, jet.2.2.2) :=
      regular.comp (f := fun pair : Jet × ℝ => (pair.1.1, pair.1.2.1, pair.1.2.2.1, pair.2)) _ (by fun_prop)
    simpa only [fderiv_apply_one_eq_deriv] using
      (joint.fderiv_succ (g := fun arg : Jet => arg.2.2.2) (by fun_prop)).clm_apply
        (contDiffAt_const (c := (1 : ℝ)))

theorem graphFlux_diff {density : Density} {field : Plane → ℝ} {point : Plane}
    (smooth : ContDiffAt ℝ 2 field point)
    (regular : ContDiffAt ℝ 2 density (point, field point, slope field point)) :
    DifferentiableAt ℝ (graphFlux density field) point := by
  have regularAxis (axis : Fin 2) := FoldedCofactorSpatialCalculus.derivAxis_contDiffAt
    (field := fun radial angular => field (radial, angular)) (order := 1) axis smooth
  have slopeSmooth : ContDiffAt ℝ 1 (slope field) point := (regularAxis 0).prodMk (regularAxis 1)
  have jetSmooth : ContDiffAt ℝ 1 (fun pos => (pos, field pos, slope field pos)) point :=
    contDiffAt_id.prodMk ((smooth.of_le (by decide)).prodMk slopeSmooth)
  exact ((momentum_smooth regular).comp point jetSmooth).differentiableAt one_ne_zero

end Cartan.AxialEulerChange
