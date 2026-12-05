import Cartan.Lib.BindingDiagonalTrace
import Cartan.Lib.PolarSectionReordering

noncomputable section

open scoped ContDiff

namespace Cartan.BindingPlaneInvariants

open BindingDiagonalTrace

def square (point : Vec 2) : ℝ := point 0 ^ 2 + point 1 ^ 2

def cubic (point : Vec 2) : ℝ := point 1 * (3 * point 0 ^ 2 - point 1 ^ 2)

theorem square_nonneg (point : Vec 2) : 0 ≤ square point := by unfold square; positivity

@[fun_prop] theorem square_smooth : ContDiff ℝ ∞ square := by unfold square; fun_prop

@[fun_prop] theorem cubic_smooth : ContDiff ℝ ∞ cubic := by unfold cubic; fun_prop

theorem cubic_first_jet : HasFDerivAt cubic (0 : Vec 2 →L[ℝ] ℝ) 0 := by
  have left : DifferentiableAt ℝ (fun point : Vec 2 => point 1) 0 := by fun_prop
  have right : DifferentiableAt ℝ (fun point : Vec 2 => 3 * point 0 ^ 2 - point 1 ^ 2) 0 := by fun_prop
  convert left.hasFDerivAt.mul right.hasFDerivAt using 1
  · rfl
  · simp

private abbrev liftPair (point : Vec 2) : Vec 4 := !₂[point 0, point 1, 0, 0]

private theorem square_eigen (point : Vec 2) : square point = ∑ index, (Polar.eigenvalues (liftPair point) index)^2 := by
  simp [square, Polar.eigenvalues, Fin.sum_univ_three]
  ring_nf
  norm_num
  ring

private theorem cubic_eigen (point : Vec 2) : cubic point = (3 * √6) * ∏ index, Polar.eigenvalues (liftPair point) index := by
  simp [cubic, Polar.eigenvalues, Fin.prod_univ_three]
  ring_nf
  norm_num [show (√6 : ℝ) ^ 3 = √6 * 6 by rw [pow_succ]; norm_num; ring]
  field_simp
  ring

private theorem eigen_permute (point : Vec 2) (perm : Equiv.Perm (Fin 3)) :
    Polar.eigenvalues (liftPair (permute perm point)) = Polar.eigenvalues (liftPair point) ∘ perm :=
  Polar.eigenvalues_reorder _ _ 1

theorem square_permute (point : Vec 2) (perm : Equiv.Perm (Fin 3)) : square (permute perm point) = square point := by
  rw [square_eigen, eigen_permute, square_eigen]
  exact Equiv.sum_comp perm (fun index => (Polar.eigenvalues (liftPair point) index) ^ 2)

theorem cubic_permute (point : Vec 2) (perm : Equiv.Perm (Fin 3)) : cubic (permute perm point) = cubic point := by
  rw [cubic_eigen, eigen_permute, cubic_eigen]
  exact congrArg ((3 * √6) * ·) (Equiv.prod_comp perm (Polar.eigenvalues (liftPair point)))

@[simp] theorem square_neg (point : Vec 2) : square (-point) = square point := by simp [square]

@[simp] theorem cubic_neg (point : Vec 2) : cubic (-point) = -cubic point := by simp [cubic]

theorem square_source (beta label : ℝ) : square (sourcePair beta label) = Real.sin beta ^ 2 := by
  change (Real.sin beta * Real.cos label)^2 + (Real.sin beta * Real.sin label)^2 = _
  rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]

theorem cubic_source (beta label : ℝ) : cubic (sourcePair beta label) = Real.sin beta ^ 3 * Real.sin (3 * label) := by
  change Real.sin beta * Real.sin label * (3 * (Real.sin beta * Real.cos label)^2 -
    (Real.sin beta * Real.sin label)^2) = _
  rw [Real.sin_three_mul]
  linear_combination 3 * Real.sin beta ^ 3 * Real.sin label * (Real.cos_sq_add_sin_sq label)

end Cartan.BindingPlaneInvariants
