import Cartan.Lib.PhysicalChamberJets

noncomputable section

open scoped InnerProductSpace ContDiff

namespace Cartan.PhysicalChamberAreaBlade

open PhysicalChamberJets

def minors (left right : Vec 4) : Vec 6 :=
  let minor := fun (first second : Fin 4) => left first * right second - left second * right first
  !₂[minor 0 1, minor 0 2, minor 0 3, minor 1 2, minor 1 3, minor 2 3]

theorem minors_smooth {order : ℕ∞ω} : ContDiff ℝ order (fun pair : Vec 4 × Vec 4 => minors pair.1 pair.2) := by
  apply contDiff_euclidean.mpr
  intro index
  fin_cases index <;> simp [minors] <;> fun_prop

theorem minors_norm_sq (frame : Fin 2 → Vec 4) :
    ‖minors (frame 0) (frame 1)‖ ^ 2 = (Matrix.gram ℝ frame).det := by
  rw [EuclideanSpace.real_norm_sq_eq, Matrix.det_fin_two]
  simp [minors, Fin.sum_univ_succ, PiLp.inner_apply, EuclideanSpace.real_norm_sq_eq, Real.norm_eq_abs, sq_abs, RCLike.inner_apply]
  ring

theorem gram_sqrt (frame : Fin 2 → Vec 4) :
    √(Matrix.gram ℝ frame).det = ‖minors (frame 0) (frame 1)‖ := by
  rw [← minors_norm_sq, Real.sqrt_sq (norm_nonneg _)]

theorem axis_basis (index : Fin 2) : axis index = Module.Basis.finTwoProd ℝ index := by
  fin_cases index <;> simp [axis, Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one]

theorem det_ne_zero_iff {target : Type*} [NormedAddCommGroup target] [InnerProductSpace ℝ target]
    (differential : (ℝ × ℝ) →L[ℝ] target) :
    (Matrix.gram ℝ (fun index => differential (axis index))).det ≠ 0 ↔ Function.Injective differential := by
  simp_rw [axis_basis]
  rw [Matrix.det_gram_ne_zero_iff_linearIndependent]
  constructor
  · exact LinearMap.injective_of_linearIndependent (f := differential.toLinearMap) (Module.Basis.finTwoProd ℝ).span_eq
  · intro hinj
    exact (Module.Basis.finTwoProd ℝ).linearIndependent.map' differential.toLinearMap (LinearMap.ker_eq_bot.mpr hinj)

theorem minors_ne_zero (differential : (ℝ × ℝ) →L[ℝ] Vec 4) (hinj : Function.Injective differential) :
    minors (differential (axis 0)) (differential (axis 1)) ≠ 0 := by
  intro zero
  have equality := minors_norm_sq (fun index => differential (axis index))
  simp only [zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at equality
  exact (det_ne_zero_iff differential).mpr hinj equality.symm

end Cartan.PhysicalChamberAreaBlade
