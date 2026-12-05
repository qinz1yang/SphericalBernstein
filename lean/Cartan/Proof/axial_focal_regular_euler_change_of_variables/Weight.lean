import Cartan.Lib.AxialFocalWeightedEuler

noncomputable section

namespace Cartan.AxialEulerChange

open AxialFocalWeightedEuler

def radialProduct (order : ℕ) (flux : Plane → Plane) (point : Plane) : ℝ :=
  weight order point * (flux point).1

def angularProduct (order : ℕ) (flux : Plane → Plane) (point : Plane) : ℝ :=
  -(point.1 * weight order point * (flux point).2)

theorem products_diff (order : ℕ) {flux : Plane → Plane} {point : Plane} (diff : DifferentiableAt ℝ flux point) :
    DifferentiableAt ℝ (radialProduct order flux) point ∧ DifferentiableAt ℝ (angularProduct order flux) point := by
  have weightDiff : DifferentiableAt ℝ (weight order) point := by unfold weight; fun_prop
  exact ⟨weightDiff.mul diff.fst, ((differentiableAt_fst.mul weightDiff).mul diff.snd).neg⟩

theorem radial_product_rule (order : ℕ) {flux : Plane → Plane} {point : Plane}
    (positive : 0 < point.1) (diff : DifferentiableAt ℝ flux point) :
    point.1 * (slope (radialProduct order flux) point).1 =
      point.1 * weight order point *
        ((slope (fun pos => (flux pos).1) point).1 + order * ((flux point).1 / point.1)) := by
  obtain ⟨radial, angular⟩ := point
  have along : DifferentiableAt ℝ (fun arg => (flux (arg, angular)).1) radial :=
    diff.fst.comp (f := fun arg : ℝ => (arg, angular)) _ (by fun_prop)
  have rate := (((hasDerivAt_pow order radial).mul_const angular).mul along.hasDerivAt).deriv
  simp only [Pi.mul_def] at rate
  change radial * deriv (fun arg => arg ^ order * angular * (flux (arg, angular)).1) radial =
    radial * (radial ^ order * angular) *
      (deriv (fun arg => (flux (arg, angular)).1) radial + order * ((flux (radial, angular)).1 / radial))
  rw [rate]
  have nonzero : radial ≠ 0 := positive.ne'
  cases order with
  | zero => simp [mul_assoc]
  | succ prev =>
    simp only [Nat.succ_sub_one, pow_succ, Nat.cast_succ]
    field_simp
    ring

theorem angular_product_rule (order : ℕ) {flux : Plane → Plane} {point : Plane}
    (positive : 0 < point.2) (diff : DifferentiableAt ℝ flux point) :
    -(slope (angularProduct order flux) point).2 =
      point.1 * weight order point *
        ((slope (fun pos => (flux pos).2) point).2 + (flux point).2 / point.2) := by
  obtain ⟨radial, angular⟩ := point
  have along : DifferentiableAt ℝ (fun arg => (flux (radial, arg)).2) angular :=
    diff.snd.comp (f := fun arg : ℝ => (radial, arg)) _ (by fun_prop)
  have rate := ((((hasDerivAt_id' angular).const_mul (radial ^ order)).const_mul radial).mul along.hasDerivAt).neg.deriv
  simp only [Pi.neg_def, Pi.mul_def] at rate
  change -deriv (fun arg => -(radial * (radial ^ order * arg) * (flux (radial, arg)).2)) angular =
    radial * (radial ^ order * angular) * (deriv (fun arg => (flux (radial, arg)).2) angular + (flux (radial, angular)).2 / angular)
  rw [rate]
  have nonzero : angular ≠ 0 := positive.ne'
  field_simp
  ring

end Cartan.AxialEulerChange
