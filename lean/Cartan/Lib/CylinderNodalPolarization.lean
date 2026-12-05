import Cartan.Defs

noncomputable section

namespace Cartan.CylinderNodalPolarization

abbrev Jet := Coords 2 × ℝ

def evaluate (form : Form) (jet : Jet) : ℝ := form.eval jet.1 jet.2

private theorem eval_coordinates (form : Form) (velocity : Coords 2) (height : ℝ) :
    form.eval velocity height =
      velocity 0 * (form.principal 0 0 * velocity 0 + form.principal 0 1 * velocity 1) +
      velocity 1 * (form.principal 1 0 * velocity 0 + form.principal 1 1 * velocity 1) +
      2 * height * (form.linear 0 * velocity 0 + form.linear 1 * velocity 1) -
      form.potential * height ^ 2 := by
  simp [Form.eval, quadratic, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

def polar (form : Form) (first second : Jet) : ℝ :=
  (evaluate form (first + second) - evaluate form first - evaluate form second) / 2

theorem polar_comm (form : Form) (first second : Jet) : polar form first second = polar form second first := by
  unfold polar
  rw [add_comm first second]
  ring

private theorem polar_add_left (form : Form) (first second third : Jet) :
    polar form (first + second) third = polar form first third + polar form second third := by
  simp [polar, evaluate, eval_coordinates]; ring

private theorem polar_add_right (form : Form) (first second third : Jet) :
    polar form first (second + third) = polar form first second + polar form first third := by
  simp [polar, evaluate, eval_coordinates]; ring

private theorem polar_smul_left (form : Form) (scalar : ℝ) (first second : Jet) :
    polar form (scalar • first) second = scalar * polar form first second := by
  simp [polar, evaluate, eval_coordinates]; ring

private theorem polar_smul_right (form : Form) (scalar : ℝ) (first second : Jet) :
    polar form first (scalar • second) = scalar * polar form first second := by
  simp [polar, evaluate, eval_coordinates]; ring

def pairing (form : Form) : Jet →ₗ[ℝ] Jet →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (polar form) (polar_add_left form) (polar_smul_left form)
    (polar_add_right form) (polar_smul_right form)

theorem pairing_self (form : Form) (jet : Jet) : pairing form jet jet = evaluate form jet := by
  change polar form jet jet = _
  simp [polar, evaluate, eval_coordinates]; ring

theorem evaluate_sum {Index : Type*} [Fintype Index] (form : Form) (coeff : Index → ℝ)
    (jets : Index → Jet) : evaluate form (∑ node, coeff node • jets node) =
    ∑ first, ∑ second, coeff first * coeff second * polar form (jets first) (jets second) := by
  rw [← pairing_self]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro first _
  apply Finset.sum_congr rfl
  intro second _
  change coeff first * (coeff second * polar form (jets second) (jets first)) = _
  rw [polar_comm form (jets second) (jets first)]
  ring

theorem eval_scale (form : Form) (scalar : ℝ) (jet : Jet) :
    evaluate form (scalar • jet) = scalar ^ 2 * evaluate form jet := by
  simp [evaluate, eval_coordinates]; ring

theorem eval_transport (form : Form) (mass gamma width height shift : ℝ)
    (velocity : Coords 2) (value : ℝ) :
    (formOf (fun vel val => mass * form.eval
      ![gamma * (vel 0 / width - shift * val), vel 1 / height] val)).eval velocity value =
    mass * form.eval ![gamma * (velocity 0 / width - shift * value), velocity 1 / height] value := by
  simp [eval_coordinates, formOf, Pi.single_apply, Matrix.of_apply, div_eq_mul_inv]
  ring

end Cartan.CylinderNodalPolarization
