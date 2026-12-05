import Cartan.Spec.axial_focal_regular_euler_change_of_variables
import Cartan.Lib.FoldedContactEulerGerms
import Cartan.Proof.axial_focal_regular_euler_change_of_variables.Coordinates
import Cartan.Proof.axial_focal_regular_euler_change_of_variables.Fiber
import Cartan.Proof.axial_focal_regular_euler_change_of_variables.Flux
import Cartan.Proof.axial_focal_regular_euler_change_of_variables.Weight

noncomputable section

open Set Filter Topology

namespace Cartan.AxialEulerChange

open AxialFocalWeightedEuler

variable {points : Field (Vec 3)} {param : ℝ} {order : ℕ} {domain : Set Plane} {density : Density}
  {mass : Plane → ℝ} {height : Field ℝ} {value : Plane → ℝ} {time label : ℝ}

private theorem chamber_terms (opened : IsOpen domain) (factors : Factors points param order domain density mass)
    (extending : FoldedAxialBarrierContact.ExtendsHeight height value)
    (inside : Interior domain (reflected value) (chart time label)) :
    let pos := chart time label
    let field := reflected value
    let flux := graphFlux density field
    FoldedContactEulerGerms.momentum 0 points param height time label = radialProduct order flux pos ∧
    FoldedContactEulerGerms.momentum 1 points param height time label = angularProduct order flux pos ∧
    FoldedContactEulerGerms.direct points param height time label =
      pos.1 * weight order pos * deriv (fun val => density (pos, val, slope field pos)) (field pos) := by
  let pos := chart time label
  let field := reflected value
  have near : ∀ᶠ loc : Plane in 𝓝 (time, label), Interior domain field (chart loc.1 loc.2) :=
    chart_continuous.continuousAt.tendsto (inside.near opened)
  have germ := near.mono fun _ interior => height_chart extending interior
  obtain ⟨radial, angular⟩ := pullback_slopes germ (inside.smooth.differentiableAt (by decide))
  have fact : ∀ val : ℝ, |val| < width → ∀ vel : Plane,
      contactDensity points param time label val (pos.1 * vel.1) (-vel.2) =
        pos.1 * weight order pos * density (pos, val, vel) := by
    simpa only [pos, chart, Real.log_exp, sub_sub_cancel] using
      (factors pos inside.mem inside.radial inside.angular).2
  have terms := fiber_change inside.radial fact inside.small (slope field pos)
  simpa only [FoldedContactEulerGerms.momentum, FoldedContactEulerGerms.direct,
    ite_true, Fin.isValue, one_ne_zero, ite_false, height_chart extending inside, radial, angular,
    radialProduct, angularProduct, graphFlux, field, pos, chart] using terms

private theorem chamber_trace (opened : IsOpen domain) (regular : RegularDensity domain density mass)
    (factors : Factors points param order domain density mass)
    (extending : FoldedAxialBarrierContact.ExtendsHeight height value)
    (inside : Interior domain (reflected value) (chart time label)) :
    contactTrace points param height time label = faceEuler order density mass (reflected value) (chart time label) := by
  let pos := chart time label
  let field := reflected value
  let flux := graphFlux density field
  have near : ∀ᶠ loc : Plane in 𝓝 (time, label), Interior domain field (chart loc.1 loc.2) :=
    chart_continuous.continuousAt.tendsto (inside.near opened)
  have diff : DifferentiableAt ℝ flux pos := graphFlux_diff inside.smooth
    (regular.smooth pos inside.mem _ inside.small _)
  obtain ⟨diffRadial, diffAngular⟩ := products_diff order diff
  have terms := chamber_terms opened factors extending inside
  have first := (pullback_slopes (near.mono fun _ interior =>
    (chamber_terms opened factors extending interior).1) diffRadial).1.trans
      (radial_product_rule order inside.radial diff)
  have second := (pullback_slopes (near.mono fun _ interior =>
    (chamber_terms opened factors extending interior).2.1) diffAngular).2.trans
      (angular_product_rule order inside.angular diff)
  have denominator : timeWeight param time / timeRate param time * Real.cos (3 * label) *
      (measureSlice points param time label).jac = pos.1 * weight order pos * mass pos := by
    simpa only [pos, chart, Real.log_exp, sub_sub_cancel] using (factors pos inside.mem inside.radial inside.angular).1
  have jacNe : pos.1 * weight order pos ≠ 0 :=
    mul_ne_zero inside.radial.ne' (mul_ne_zero (pow_ne_zero order inside.radial.ne') inside.angular.ne')
  have cancel (radial angular direct driftRadial driftAngular : ℝ) :
      (pos.1 * weight order pos * (radial + order * driftRadial) +
       pos.1 * weight order pos * (angular + driftAngular) - pos.1 * weight order pos * direct) /
        (pos.1 * weight order pos * mass pos) = (radial + angular - direct + order * driftRadial + driftAngular) / mass pos := by
    rw [← mul_add, ← mul_sub, mul_div_mul_left _ _ jacNe]
    ring
  change (derivAxis 0 (FoldedContactEulerGerms.momentum 0 points param height) time label +
    derivAxis 1 (FoldedContactEulerGerms.momentum 1 points param height) time label -
    FoldedContactEulerGerms.direct points param height time label) / _ = _
  rw [first, second, terms.2.2, denominator]
  simp only [faceEuler, ite_eq_right inside.radial.ne', ite_eq_right inside.angular.ne']
  exact cancel _ _ _ _ _

end Cartan.AxialEulerChange

namespace Cartan.Proof

open AxialFocalWeightedEuler AxialEulerChange

theorem axial_focal_regular_euler_change_of_variables : Cartan.Spec.axial_focal_regular_euler_change_of_variables := by
  intro points param order domain density mass opened regular factors site atSite mem height value extending smooth small
  filter_upwards [inward_interior opened atSite mem smooth small] with step inside
  have coordEq : chart (Real.log (site.1 + step)) (site.2 - step) = inward site step := by
    apply Prod.ext
    · exact Real.exp_log inside.radial
    · change wall - (site.2 - step) = wall - site.2 + step
      ring
  rw [← coordEq]
  exact chamber_trace opened regular factors extending (coordEq.symm ▸ inside)

end Cartan.Proof
