import Mathlib

noncomputable section

namespace Cartan.PositiveQuadraticCurvature

theorem sqrt_second_pos (constant mixed leading : ℝ) (hl : 0 < leading)
    (hp : ∀ time : ℝ, 0 < constant + mixed * time + leading * time ^ 2) :
    0 < deriv (deriv (fun time : ℝ => Real.sqrt (constant + mixed * time + leading * time ^ 2))) 0 := by
  let poly := fun time : ℝ => constant + mixed * time + leading * time ^ 2
  let root := fun time : ℝ => Real.sqrt (poly time)
  have hc : 0 < constant := by simpa using hp 0
  have disc : mixed ^ 2 < 4 * leading * constant := by
    have hmin := hp (-(mixed / (2 * leading)))
    field_simp [hl.ne'] at hmin
    nlinarith
  have poly_deriv (time : ℝ) : HasDerivAt poly (mixed + 2 * leading * time) time := by
    have hd : HasDerivAt poly _ time := ((hasDerivAt_const time constant).add
      ((hasDerivAt_id time).const_mul mixed)).add (((hasDerivAt_id time).pow 2).const_mul leading)
    convert hd using 1 <;> simp <;> ring
  have root_deriv (time : ℝ) : HasDerivAt root ((mixed + 2 * leading * time) / (2 * root time)) time :=
    (poly_deriv time).sqrt (hp time).ne'
  have first_eq : deriv root = fun time => (mixed + 2 * leading * time) / (2 * root time) :=
    funext fun time => (root_deriv time).deriv
  change 0 < deriv (deriv root) 0
  rw [first_eq]
  have hroot : 0 < root 0 := Real.sqrt_pos.mpr (hp 0)
  have hsquare : root 0 ^ 2 = constant := by simpa [root, poly] using Real.sq_sqrt (hp 0).le
  have numer := (hasDerivAt_const (0 : ℝ) mixed).add ((hasDerivAt_id (0 : ℝ)).const_mul (2 * leading))
  have denom := (root_deriv 0).const_mul 2
  have quotDeriv : HasDerivAt (fun time : ℝ => (mixed + 2 * leading * time) / (2 * root time)) _ 0 :=
    numer.div denom (by change 2 * root 0 ≠ 0; positivity)
  rw [quotDeriv.deriv]
  apply div_pos _ (sq_pos_of_pos (mul_pos (by norm_num) hroot))
  simp only [Pi.add_apply, mul_one, zero_add, id_eq, mul_zero, add_zero]
  field_simp [hroot.ne']
  nlinarith only [disc, congrArg (leading * ·) hsquare]

end Cartan.PositiveQuadraticCurvature
