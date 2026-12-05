import Cartan.Proof.folded_binding_open_euler_order.Lines
import Cartan.Lib.FoldedBindingContactGerms
import Cartan.Lib.FoldedContactEulerGerms

noncomputable section

open Filter Topology

namespace Cartan.BindingOpenEuler

open FoldedBindingContactGerms

private theorem raw_eq {points : Field (Vec 3)} {param : ℝ} {arg : Jet} (inside : arg.1.2 < wall) :
    raw points param arg = (wall - arg.1.2) * dividedDensity points param arg := by
  simp only [raw, dividedDensity, divideWall, ite_eq_right inside.ne]
  rw [mul_comm, div_mul_cancel₀ _ (sub_ne_zero.mpr inside.ne')]

theorem raw_smooth {points : Field (Vec 3)} {param value : ℝ} {site : Plane}
    (inside : site.2 < wall) (reg : RegularAt points param site.1 site.2 value) (slope : Plane) :
    ContDiffAt ℝ 2 (raw points param) (site, value, slope) := by
  have factor : ContDiffAt ℝ 2 (fun arg : Jet => wall - arg.1.2) (site, value, slope) := by fun_prop
  apply (factor.mul (reg.1 slope)).congr_of_eventuallyEq
  have near : ∀ᶠ arg : Jet in 𝓝 (site, value, slope), arg.1.2 < wall :=
    (show ContinuousAt (fun arg : Jet => arg.1.2) (site, value, slope) by fun_prop).eventually_lt continuousAt_const inside
  filter_upwards [near] with arg less using raw_eq less

theorem raw_positive {points : Field (Vec 3)} {param value : ℝ} {site : Plane}
    (inside : site.2 < wall) (reg : RegularAt points param site.1 site.2 value)
    (positive : NonnegativeSlopeHessianAt points param site.1 site.2 value) (slope velocity : Plane) :
    0 ≤ Hess (raw points param) (site, value, slope) (vertical velocity) (vertical velocity) := by
  let curve := fun step : ℝ => ((site, value, slope + step • velocity) : Jet)
  have start : curve 0 = (site, value, slope) := by simp [curve]
  have line (step : ℝ) : HasDerivAt curve (vertical velocity) step := by
    exact (hasDerivAt_const step site).prodMk ((hasDerivAt_const step value).prodMk
      (by simpa using (((hasDerivAt_id' step).smul_const velocity).const_add slope)))
  have equal : (fun step => raw points param (curve step)) =
      fun step => (wall - site.2) * dividedDensity points param (curve step) := funext fun _ => raw_eq inside
  rw [← affine_second (raw_smooth inside reg slope) start line, equal, deriv_const_mul_field', deriv_const_mul_field]
  exact mul_nonneg (sub_nonneg.mpr inside.le) (positive slope velocity)

theorem mass_positive {points : Field (Vec 3)} {param value : ℝ} {site : Plane}
    (inside : site.2 < wall) (reg : RegularAt points param site.1 site.2 value) :
    0 < FoldedContactEulerGerms.mass points param site.1 site.2 := by
  have pos := reg.2.2
  change 0 < divideWall _ site.2 at pos
  rw [divideWall, ite_eq_right inside.ne] at pos
  exact (div_pos_iff_of_pos_right (sub_pos.mpr inside)).mp pos

end Cartan.BindingOpenEuler
