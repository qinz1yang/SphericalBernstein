import Cartan.Defs

noncomputable section

open Matrix
open scoped Matrix.Norms.Frobenius

namespace Cartan.FoldedCayleySignedCoordinates

def indexPerm : Equiv.Perm (Fin 6) := Equiv.swap 4 5

def coordSign (axis : Fin 6) : ℝ := if axis = 0 then 1 else -1

@[simp] theorem perm_twice (axis : Fin 6) : indexPerm (indexPerm axis) = axis :=
  Equiv.swap_apply_self _ _ _

@[simp] theorem sign_perm (axis : Fin 6) : coordSign (indexPerm axis) = coordSign axis := by
  fin_cases axis <;> norm_num [coordSign, indexPerm, Equiv.swap_apply_def]

@[simp] theorem sign_square (axis : Fin 6) : coordSign axis ^ 2 = 1 := by
  simp [coordSign, apply_ite (fun value : ℝ => value ^ 2)]

@[simp] theorem sign_cancel (axis : Fin 6) (value : ℝ) :
    coordSign axis * (coordSign axis * value) = value := by
  rw [← mul_assoc, ← sq, sign_square, one_mul]

def reflectCoord (point : Coords 6) : Coords 6 := fun axis => coordSign axis * point (indexPerm axis)

theorem reflect_twice (point : Coords 6) : reflectCoord (reflectCoord point) = point := by
  funext axis
  simp [reflectCoord]

theorem reflect_center (time label height : ℝ) :
    reflectCoord ![time,label,height,0,0,0] = ![time,-label,-height,0,0,0] := by
  funext axis
  fin_cases axis <;> norm_num [reflectCoord, coordSign, indexPerm, Equiv.swap_apply_def]

theorem update_reflect (point : Coords 6) (axis : Fin 6) (value : ℝ) :
    Function.update (reflectCoord point) axis value =
      reflectCoord (Function.update point (indexPerm axis) (coordSign axis * value)) := by
  funext slot
  by_cases same : slot = axis
  · subst slot
    simp [reflectCoord]
  · simp [reflectCoord, Function.update_of_ne, same]

theorem coordinateDeriv_reflect {Target : Type*} [NormedAddCommGroup Target] [NormedSpace ℝ Target]
    (field : Coords 6 → Target) (motion : Target ≃L[ℝ] Target)
    (law : ∀ point, field (reflectCoord point) = motion (field point))
    (point : Coords 6) (axis : Fin 6) :
    coordinateDeriv field (reflectCoord point) axis =
      coordSign axis • motion (coordinateDeriv field point (indexPerm axis)) := by
  let curve := fun value => field (Function.update point (indexPerm axis) value)
  simp only [coordinateDeriv, update_reflect, law]
  change deriv (fun value => (motion ∘ curve) (coordSign axis * value))
      (coordSign axis * point (indexPerm axis)) = coordSign axis • motion (deriv curve _)
  rw [deriv_comp_mul_left, sign_cancel]
  simp only [deriv, motion.comp_fderiv, ContinuousLinearMap.comp_apply]
  rfl

end Cartan.FoldedCayleySignedCoordinates
