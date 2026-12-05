import Cartan.Lib.PhysicalJetWeakEquation
import Cartan.Lib.EllipticInteriorRegularity

noncomputable section

open Cartan.DivergenceJets InnerProductSpace Set Metric MeasureTheory
open scoped ContDiff Topology NNReal

set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

namespace Cartan.FrozenGradientSystem

variable {dim : ℕ}

abbrev Endomorphism (dim : ℕ) := Space dim →L[ℝ] Space dim

def row (index : Fin dim) : Endomorphism dim →L[ℝ] Space dim :=
  (toDual ℝ (Space dim)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((EuclideanSpace.proj index (𝕜 := ℝ)).postcomp (Space dim))

theorem row_inner (index : Fin dim) (jac : Endomorphism dim) (vec : Space dim) :
    inner ℝ (row index jac) vec = (jac vec) index := by
  exact congrArg (fun form : Space dim →L[ℝ] ℝ => form vec)
    ((toDual ℝ (Space dim)).apply_symm_apply _)

def tracePair (matrix : Endomorphism dim) : Endomorphism dim →L[ℝ] ℝ :=
  ∑ index : Fin dim, ((EuclideanSpace.proj index (𝕜 := ℝ)).comp matrix).comp
    (ContinuousLinearMap.apply ℝ (Space dim) (axis index))

theorem tracePair_apply (matrix jac : Endomorphism dim) :
    tracePair matrix jac = ∑ index : Fin dim, (matrix (jac (axis index))) index := by
  simp [tracePair]

def entry (index column : Fin dim) : Endomorphism dim →L[ℝ] ℝ :=
  (EuclideanSpace.proj index (𝕜 := ℝ)).comp (ContinuousLinearMap.apply ℝ (Space dim) (axis column))

def traceMap : Endomorphism dim →L[ℝ] Endomorphism dim →L[ℝ] ℝ :=
  ∑ index : Fin dim, ∑ column : Fin dim, (entry index column).smulRight (entry column index)

theorem traceMap_apply (matrix : Endomorphism dim) : traceMap matrix = tracePair matrix := by
  ext jac
  simp only [traceMap, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, tracePair_apply]
  apply Finset.sum_congr rfl
  intro index _
  change _ = ((EuclideanSpace.proj index (𝕜 := ℝ)).comp matrix) _
  rw [eval_eq_sum_axis]
  simp [entry, mul_comm]

def baseForm (base : Endomorphism dim) : Endomorphism dim →L[ℝ] Endomorphism dim →L[ℝ] ℝ :=
  ∑ index : Fin dim, (innerSL ℝ).bilinearComp (base.comp (row index)) (row index)

def principal (base matrix : Endomorphism dim) :
    Endomorphism dim →L[ℝ] Endomorphism dim →L[ℝ] ℝ :=
  baseForm base +
    (tracePair matrix - tracePair base).smulRight (tracePair (ContinuousLinearMap.id ℝ (Space dim)))

theorem principal_apply (base matrix first second : Endomorphism dim) :
    principal base matrix first second =
      (∑ index : Fin dim, inner ℝ (base (row index first)) (row index second)) +
        (tracePair matrix first - tracePair base first) * tracePair (ContinuousLinearMap.id ℝ _) second := by
  simp [principal, baseForm]

theorem principal_lipschitz (base : Endomorphism dim) :
    ∃ cap : ℝ≥0, LipschitzWith cap (principal base) := by
  have eqn : principal base = fun matrix => principal base base +
      ((traceMap (dim := dim)) (matrix - base)).smulRight (tracePair (ContinuousLinearMap.id ℝ _)) := by
    funext matrix
    ext first second
    simp [principal_apply, map_sub, traceMap_apply]
  rw [eqn]
  let right := ContinuousLinearMap.smulRightL ℝ (Endomorphism dim) (Endomorphism dim →L[ℝ] ℝ)
  have linear := (right.flip (tracePair (ContinuousLinearMap.id ℝ (Space dim)))).lipschitz
  have composed := linear.comp (traceMap (dim := dim)).lipschitz
  refine ⟨‖right.flip (tracePair (ContinuousLinearMap.id ℝ (Space dim)))‖₊ * ‖traceMap (dim := dim)‖₊,
    LipschitzWith.of_dist_le_mul fun left rightArg => ?_⟩
  rw [dist_eq_norm, add_sub_add_left_eq_sub, dist_eq_norm]
  change ‖(right.flip _) (traceMap (left - base)) - (right.flip _) (traceMap (rightArg - base))‖ ≤ _
  simpa only [dist_eq_norm, Function.comp_apply, sub_sub_sub_cancel_right] using
    composed.dist_le_mul (left - base) (rightArg - base)

theorem opNorm_sq_le_rows (jac : Endomorphism dim) :
    ‖jac‖ ^ 2 ≤ ∑ index : Fin dim, ‖row index jac‖ ^ 2 := by
  let size := ∑ index : Fin dim, ‖row index jac‖ ^ 2
  have nonneg : 0 ≤ size := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have root := Real.sq_sqrt nonneg
  have bound : ‖jac‖ ≤ Real.sqrt size := by
    apply jac.opNorm_le_bound (Real.sqrt_nonneg _)
    intro vec
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, root, show size = _ from rfl, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro index _
    rw [← row_inner, ← mul_pow, ← sq_abs (inner ℝ _ _)]
    exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 (abs_real_inner_le_norm _ _)
  exact ((sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).2 bound).trans_eq root

theorem elliptic_of_close {base matrix : Endomorphism dim} {lower : ℝ} (pos : 0 ≤ lower)
    (elliptic : ∀ vec, lower * ‖vec‖ ^ 2 ≤ inner ℝ (base vec) vec)
    (close : ‖principal base matrix - principal base base‖ ≤ lower / 2) (jac : Endomorphism dim) :
    lower / 2 * ‖jac‖ ^ 2 ≤ principal base matrix jac jac := by
  have frozen : lower * ‖jac‖ ^ 2 ≤ principal base base jac jac := by
    rw [principal_apply, sub_self, zero_mul, add_zero]
    exact (mul_le_mul_of_nonneg_left (opNorm_sq_le_rows jac) pos).trans (by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun index _ => elliptic _)
  have drift := (principal base base - principal base matrix).le_opNorm₂ jac jac
  simp only [sub_apply, Real.norm_eq_abs] at drift
  rw [norm_sub_rev] at drift
  have size := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right close (norm_nonneg jac)) (norm_nonneg jac)
  linarith only [frozen, (le_abs_self _).trans (drift.trans size),
    show lower / 2 * ‖jac‖ * ‖jac‖ = lower / 2 * ‖jac‖ ^ 2 by ring]

theorem tracePair_fderiv (matrix : Endomorphism dim) {field : Space dim → Space dim}
    {point : Space dim} (regular : DifferentiableAt ℝ field point) :
    tracePair matrix (fderiv ℝ field point) =
      fieldDivergence (fun pos => matrix (field pos)) point := by
  rw [tracePair_apply]
  apply Finset.sum_congr rfl
  intro index _
  exact (congrArg (fun deriv : Endomorphism dim => deriv (axis index) index)
    (matrix.hasFDerivAt.comp point regular.hasFDerivAt).fderiv).symm

theorem inner_fderiv_gradient {value : Space dim → ℝ} {point : Space dim}
    (regular : ContDiffAt ℝ 2 value point) (left right : Space dim) :
    inner ℝ (fderiv ℝ (gradient value) point left) right =
      fderiv ℝ (fderiv ℝ value) point left right := by
  let decode := (toDual ℝ (Space dim)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have deriv := decode.hasFDerivAt.comp point
    ((regular.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)).hasFDerivAt
  change inner ℝ (fderiv ℝ (decode ∘ fderiv ℝ value) point left) right = _
  rw [deriv.fderiv]
  exact congrArg (fun form : Space dim →L[ℝ] ℝ => form right)
    ((toDual ℝ (Space dim)).apply_symm_apply _)

theorem gradient_symmetric {value : Space dim → ℝ} {point : Space dim}
    (regular : ContDiffAt ℝ 2 value point) (left right : Space dim) :
    inner ℝ (fderiv ℝ (gradient value) point left) right =
      inner ℝ (fderiv ℝ (gradient value) point right) left := by
  rw [inner_fderiv_gradient regular, inner_fderiv_gradient regular]
  exact (regular.isSymmSndFDerivAt (by simp)).eq left right

theorem tracePair_hessian {value : Space dim → ℝ} {point : Space dim}
    (regular : ContDiffAt ℝ 2 value point) (matrix : Endomorphism dim) :
    tracePair matrix (fderiv ℝ (gradient value) point) =
      ∑ index : Fin dim, ∑ column : Fin dim,
        inner ℝ (axis index) (matrix (axis column)) *
          iteratedFDeriv ℝ 2 value point ![axis index, axis column] := by
  rw [tracePair_apply]
  apply Finset.sum_congr rfl
  intro index _
  change ((EuclideanSpace.proj index (𝕜 := ℝ)).comp matrix) _ = _
  rw [eval_eq_sum_axis]
  apply Finset.sum_congr rfl
  intro column _
  have entry := inner_fderiv_gradient regular (axis index) (axis column)
  simpa [axis, EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_left,
    iteratedFDeriv_two_apply, mul_comm] using congrArg
      (fun val : ℝ => val * (matrix (axis column)) index) entry

end Cartan.FrozenGradientSystem
