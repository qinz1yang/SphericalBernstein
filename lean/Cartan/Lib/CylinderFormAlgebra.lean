import Cartan.Lib.CylinderTailSquare

noncomputable section

namespace Cartan.CylinderFormAlgebra

theorem eval_coords (form : Form) (vel : Coords 2) (value : ℝ) :
    form.eval vel value = vel 0 * (form.principal 0 0 * vel 0 + form.principal 0 1 * vel 1) +
      vel 1 * (form.principal 1 0 * vel 0 + form.principal 1 1 * vel 1) +
      2 * value * (form.linear 0 * vel 0 + form.linear 1 * vel 1) - form.potential * value ^ 2 := by
  have pair : ![vel 0, vel 1] = vel := by funext axis; fin_cases axis <;> rfl
  simpa only [pair] using CylinderTailSquare.eval_pair form (vel 0) (vel 1) value

theorem eval_scaled (form : Form) (first second value factor : ℝ) :
    form.eval ![factor * first, factor * second] (factor * value) =
      factor ^ 2 * form.eval ![first, second] value := by
  simp [eval_coords]; ring

theorem diagonal_polarization (form : Form) (vel : Coords 2) (value weight : ℝ) :
    weight / 2 * (form.eval (vel + vel) (value + value) - form.eval vel value -
      form.eval vel value) = weight * form.eval vel value := by
  simp only [eval_coords, Pi.add_apply]; ring

theorem transformed_eval (form : Form) (factor rate dx dz shift : ℝ) (vel : Coords 2) (value : ℝ) :
    (formOf fun speed height => factor * form.eval
      ![rate * (speed 0 / dx - shift * height), speed 1 / dz] height).eval vel value =
    factor * form.eval ![rate * (vel 0 / dx - shift * value), vel 1 / dz] value := by
  simp [eval_coords, formOf, Pi.single_apply, div_eq_mul_inv, Matrix.of_apply]
  ring

theorem adjusted_eval (form : Form) (vx vz divergence weight : ℝ) (hw : weight ≠ 0)
    (vel : Coords 2) (value : ℝ) :
    weight * (Form.mk form.principal (form.linear - ![vx / weight, vz / weight])
      (form.potential + divergence / weight)).eval vel value =
      weight * form.eval vel value - (vx * (2 * value * vel 0) + vz * (2 * value * vel 1) +
      divergence * value ^ 2) := by
  simp only [eval_coords, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons]; field_simp; ring

end Cartan.CylinderFormAlgebra
