import Cartan.Lib.PhysicalJetDivergenceEquation

noncomputable section

open Metric InnerProductSpace
open scoped ContDiff

namespace Cartan.DivergenceJets

namespace Lift

variable {dim : ℕ}

def tail : Space (dim + 1) →L[ℝ] Space dim :=
  (EuclideanSpace.equiv (Fin dim) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun index => EuclideanSpace.proj index.succ)

def insert : Space dim →L[ℝ] Space (dim + 1) :=
  (EuclideanSpace.equiv (Fin (dim + 1)) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (Fin.cons 0 (fun index : Fin dim => EuclideanSpace.proj index)))

abbrev head : Space (dim + 1) →L[ℝ] ℝ := EuclideanSpace.proj 0

@[simp] theorem tail_apply (vec : Space (dim + 1)) (index : Fin dim) : tail vec index = vec index.succ := rfl
@[simp] theorem insert_head (vec : Space dim) : insert vec 0 = 0 := rfl
@[simp] theorem insert_succ (vec : Space dim) (index : Fin dim) : insert vec index.succ = vec index := rfl

@[simp] theorem tail_insert (vec : Space dim) : tail (insert vec) = vec := by ext; rfl

theorem norm_split (vec : Space (dim + 1)) : ‖vec‖ ^ 2 = (vec 0) ^ 2 + ‖tail vec‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, EuclideanSpace.real_norm_sq_eq]
  rfl

theorem tail_norm_le (vec : Space (dim + 1)) : ‖tail vec‖ ≤ ‖vec‖ := by
  nlinarith [norm_split vec, sq_nonneg (vec 0), norm_nonneg vec, norm_nonneg (tail vec)]

theorem head_abs_le (vec : Space (dim + 1)) : |vec 0| ≤ ‖vec‖ := by
  nlinarith [norm_split vec, sq_nonneg ‖tail vec‖, sq_abs (vec 0), norm_nonneg vec, abs_nonneg (vec 0)]

@[simp] theorem norm_insert (vec : Space dim) : ‖insert vec‖ = ‖vec‖ := by
  have eq := norm_split (insert vec)
  simp only [insert_head, tail_insert, zero_pow (by decide : 2 ≠ 0), zero_add] at eq
  nlinarith [norm_nonneg (insert vec), norm_nonneg vec]

@[simp] theorem tail_axis_zero : tail (axis (0 : Fin (dim + 1))) = 0 := by
  ext index
  simp [axis]

@[simp] theorem tail_axis_succ (index : Fin dim) : tail (axis index.succ) = axis index := by
  ext coordinate
  simp [axis, PiLp.single_apply]

def join (vertical : ℝ) (horizontal : Space dim) : Space (dim + 1) :=
  vertical • axis 0 + insert horizontal

@[simp] theorem join_zero (vertical : ℝ) (horizontal : Space dim) : join vertical horizontal 0 = vertical := by
  simp [join, axis]

@[simp] theorem join_succ (vertical : ℝ) (horizontal : Space dim) (index : Fin dim) :
    join vertical horizontal index.succ = horizontal index := by simp [join, axis]

theorem norm_join_le (vertical : ℝ) (horizontal : Space dim) : ‖join vertical horizontal‖ ≤ |vertical| + ‖horizontal‖ := by
  calc
    _ ≤ ‖vertical • (axis 0 : Space (dim + 1))‖ + ‖insert horizontal‖ := norm_add_le ..
    _ = _ := by simp [axis, norm_smul]

theorem inner_join (vec : Space (dim + 1)) (vertical : ℝ) (horizontal : Space dim) :
    inner ℝ vec (join vertical horizontal) = vec 0 * vertical + inner ℝ (tail vec) horizontal := by
  simp [PiLp.inner_apply, Fin.sum_univ_succ, mul_comm]

def liftOperator (principal : Space dim →L[ℝ] Space dim) (forcing : Space dim) (bound : ℝ) :
    Space (dim + 1) →L[ℝ] Space (dim + 1) :=
  ((1 + bound ^ 2) • (head (dim := dim))).smulRight (axis 0) +
    insert.comp (principal.comp tail - head.smulRight forcing)

theorem liftOperator_apply (principal : Space dim →L[ℝ] Space dim) (forcing : Space dim) (bound : ℝ)
    (vec : Space (dim + 1)) : liftOperator principal forcing bound vec =
      join ((1 + bound ^ 2) * vec 0) (principal (tail vec) - vec 0 • forcing) := rfl

theorem liftOperator_coercive {principal : Space dim →L[ℝ] Space dim} {forcing : Space dim} {bound : ℝ}
    (coercive : ∀ vec, 2 * ‖vec‖ ^ 2 ≤ inner ℝ vec (principal vec)) (forceBound : ‖forcing‖ ≤ bound)
    (vec : Space (dim + 1)) : ‖vec‖ ^ 2 ≤ inner ℝ vec (liftOperator principal forcing bound vec) := by
  rw [liftOperator_apply, inner_join, inner_sub_right, real_inner_smul_right, norm_split]
  have mixed : vec 0 * inner ℝ (tail vec) forcing ≤ |vec 0| * (‖tail vec‖ * bound) := by
    calc
      _ ≤ |vec 0 * inner ℝ (tail vec) forcing| := le_abs_self _
      _ = |vec 0| * |inner ℝ (tail vec) forcing| := abs_mul ..
      _ ≤ _ := by gcongr; exact (abs_real_inner_le_norm ..).trans (mul_le_mul_of_nonneg_left forceBound (norm_nonneg _))
  nlinarith [coercive (tail vec), sq_nonneg (‖tail vec‖ - |vec 0| * bound),
    sq_abs (vec 0), mul_nonneg (mul_nonneg (norm_nonneg (tail vec)) (abs_nonneg (vec 0)))
      ((norm_nonneg _).trans forceBound),
    show (|vec 0| * bound)^2 = (vec 0)^2 * bound^2 by rw [mul_pow, sq_abs]]

theorem liftOperator_bounded {principal : Space dim →L[ℝ] Space dim} {forcing : Space dim} {bound cap : ℝ}
    (bounded : ∀ vec, ‖principal vec‖ ≤ cap * ‖vec‖) (capNonneg : 0 ≤ cap) (forceBound : ‖forcing‖ ≤ bound)
    (vec : Space (dim + 1)) : ‖liftOperator principal forcing bound vec‖ ≤ (1 + bound ^ 2 + cap + bound) * ‖vec‖ := by
  have boundNonneg := (norm_nonneg _).trans forceBound
  rw [liftOperator_apply]
  calc
    _ ≤ |(1 + bound ^ 2) * vec 0| + ‖principal (tail vec) - vec 0 • forcing‖ := norm_join_le ..
    _ ≤ (1 + bound ^ 2) * |vec 0| + (‖principal (tail vec)‖ + ‖vec 0 • forcing‖) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 + bound ^ 2)]
      exact add_le_add le_rfl (norm_sub_le (principal (tail vec)) (vec 0 • forcing))
    _ ≤ (1 + bound ^ 2) * ‖vec‖ + (cap * ‖vec‖ + ‖vec‖ * bound) := by
      rw [norm_smul, Real.norm_eq_abs]
      apply add_le_add (mul_le_mul_of_nonneg_left (head_abs_le vec) (by positivity))
      apply add_le_add ((bounded _).trans (mul_le_mul_of_nonneg_left (tail_norm_le _) capNonneg))
      exact mul_le_mul (head_abs_le _) forceBound (norm_nonneg _) (norm_nonneg _)
    _ = _ := by ring

def liftValue (value : Space dim → ℝ) (pos : Space (dim + 1)) : ℝ := value (tail pos) + pos 0

theorem gradient_liftValue {value : Space dim → ℝ} {pos : Space (dim + 1)}
    (regular : DifferentiableAt ℝ value (tail pos)) : gradient (liftValue value) pos = join 1 (gradient value (tail pos)) := by
  have deriv := (regular.hasFDerivAt.comp pos tail.hasFDerivAt).add ((head (dim := dim)).hasFDerivAt (x := pos))
  have derivEq : fderiv ℝ (liftValue value) pos = _ := deriv.fderiv
  ext index
  have coord (function : Space (dim + 1) → ℝ) (loc : Space (dim + 1)) (coordinate : Fin (dim + 1)) :
      gradient function loc coordinate = fderiv ℝ function loc (axis coordinate) := by
    rw [← inner_gradient_left (f := function), axis, EuclideanSpace.inner_single_right]; simp
  rw [coord, derivEq]
  refine Fin.cases ?_ (fun number => ?_) index
  · simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, tail_axis_zero,
      map_zero, zero_add, join_zero]
    simp [head, axis]
  · have h := inner_gradient_left (f := value) (x := tail pos) (y := axis number)
    rw [axis, EuclideanSpace.inner_single_right] at h
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, tail_axis_succ, join_succ]
    simpa [head, axis] using h.symm

def liftField (mass : ℝ) (field : Space dim → Space dim) (pos : Space (dim + 1)) : Space (dim + 1) :=
  join mass (field (tail pos))

theorem divergence_liftField (mass : ℝ) {field : Space dim → Space dim} {pos : Space (dim + 1)}
    (regular : DifferentiableAt ℝ field (tail pos)) :
    fieldDivergence (liftField mass field) pos = fieldDivergence field (tail pos) := by
  have deriv := (insert.hasFDerivAt.comp pos (regular.hasFDerivAt.comp pos tail.hasFDerivAt)).const_add
    (mass • (axis 0 : Space (dim + 1)))
  have derivEq : fderiv ℝ (liftField mass field) pos = _ := deriv.fderiv
  unfold fieldDivergence
  rw [derivEq, Fin.sum_univ_succ]
  simp

end Lift

end Cartan.DivergenceJets
