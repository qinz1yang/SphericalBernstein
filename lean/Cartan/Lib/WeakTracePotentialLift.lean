import Cartan.Lib.WeakTraceBallApproximation
import Cartan.Lib.ForcedDivergenceLift
import Cartan.Lib.ClassicalDivergenceMoser
import Cartan.Lib.InteriorSchauderGain

noncomputable section

open Cartan.DivergenceJets Cartan.DivergenceJets.Lift Cartan.DivergenceJets.Interior
open Metric Filter InnerProductSpace
open scoped Topology ContDiff

namespace Cartan.WeakTracePotentialLift

variable {dim : ℕ}

abbrev Operator (dim : ℕ) := Space dim →L[ℝ] Space dim

def horizontalMap : Operator dim →L[ℝ] Operator (dim + 1) :=
  (ContinuousLinearMap.compL ℝ _ _ _ Lift.insert).comp
    ((ContinuousLinearMap.compL ℝ _ _ _).flip (tail (dim := dim)))

def block (weight : ℝ) (op : Operator dim) : Operator (dim + 1) :=
  weight • head.smulRight (axis 0) + horizontalMap op

theorem block_apply (weight : ℝ) (op : Operator dim) (vec : Space (dim+1)) :
    block weight op vec = join (weight * vec 0) (op (tail vec)) := by
  simp [block, horizontalMap, Lift.join, smul_smul, head]

theorem block_coercive {lower weight : ℝ} {op : Operator dim} (vertical : lower ≤ weight)
    (coercive : ∀ vec, lower * ‖vec‖ ^ 2 ≤ inner ℝ (op vec) vec) (vec : Space (dim + 1)) :
    lower * ‖vec‖ ^ 2 ≤ inner ℝ (block weight op vec) vec := by
  rw [real_inner_comm, block_apply, inner_join, norm_split, real_inner_comm (op (tail vec))]
  nlinarith [coercive (tail vec), mul_nonneg (sub_nonneg.mpr vertical) (sq_nonneg (vec 0))]

def factor (point : Space (dim + 1)) : ℝ := 1 + point 0

def primitive (point : Space (dim + 1)) : ℝ := point 0 + (point 0)^2 * (2 : ℝ)⁻¹

def firstValue (value : Space dim → ℝ) (point : Space (dim + 1)) : ℝ :=
  factor point * value (tail point)

def firstOp (base : ℝ) (op : Space dim → Operator dim) (potential : Space dim → ℝ)
    (point : Space (dim + 1)) : Operator (dim + 1) :=
  block (base - primitive point * potential (tail point)) (op (tail point))

def totalValue (value : Space dim → ℝ) := liftValue (firstValue value)

def totalOp (base : ℝ) (op : Space dim → Operator dim) (potential load : Space dim → ℝ)
    (point : Space ((dim+1)+1)) : Operator ((dim+1)+1) :=
  block (base + point 0 * factor (tail point) * load (tail (tail point)))
    (firstOp base op potential (tail point))

theorem div_eq {field : Space dim → Space dim} {point : Space dim}
    (reg : DifferentiableAt ℝ field point) :
    EllipticRegularity.fieldDivergence field point = fieldDivergence field point := by
  apply Finset.sum_congr rfl
  intro index _
  exact congrArg (fun form : Space dim →L[ℝ] ℝ => form (axis index))
    (((EuclideanSpace.proj index (𝕜 := ℝ)).hasFDerivAt.comp point reg.hasFDerivAt).fderiv)

theorem gradient_first {value : Space dim → ℝ} {point : Space (dim+1)}
    (reg : DifferentiableAt ℝ value (tail point)) : gradient (firstValue value) point =
    join (value (tail point)) (factor point • gradient value (tail point)) := by
  have fac : HasFDerivAt (factor (dim := dim)) head point :=
    (head.hasFDerivAt (x := point)).const_add 1
  have der : fderiv ℝ (firstValue value) point = _ :=
    (fac.mul (reg.hasFDerivAt.comp point tail.hasFDerivAt)).fderiv
  ext index
  rw [gradient_coordinate, der]
  refine Fin.cases ?_ (fun num => ?_) index
  · simp [head, axis]
  · simp [head, axis, gradient_coordinate]

theorem divergence_join {vertical scale : Space (dim + 1) → ℝ} {field : Space dim → Space dim}
    {point : Space (dim + 1)} (vert : DifferentiableAt ℝ vertical point)
    (sc : DifferentiableAt ℝ scale point) (hor : DifferentiableAt ℝ field (tail point))
    (indep : ∀ index : Fin dim, fderiv ℝ scale point (axis index.succ) = 0) :
    fieldDivergence (fun loc => join (vertical loc) (scale loc • field (tail loc))) point =
      fderiv ℝ vertical point (axis 0) + scale point * fieldDivergence field (tail point) := by
  have der : fderiv ℝ (fun loc => join (vertical loc) (scale loc • field (tail loc))) point = _ :=
    ((vert.hasFDerivAt.smul_const (axis 0)).add (Lift.insert.hasFDerivAt.comp point
      (sc.hasFDerivAt.smul (hor.hasFDerivAt.comp point tail.hasFDerivAt)))).fderiv
  unfold fieldDivergence
  rw [der, Fin.sum_univ_succ, Finset.mul_sum]
  congr 1
  · simp [axis]
  · apply Finset.sum_congr rfl
    intro index _
    simp [indep, axis]

private theorem factor_smooth : ContDiff ℝ ∞ (factor (dim := dim)) := contDiff_const.add head.contDiff

theorem firstValue_smoothAt {value : Space dim → ℝ} {point : Space (dim+1)}
    (reg : ContDiffAt ℝ ∞ value (tail point)) : ContDiffAt ℝ ∞ (firstValue value) point :=
  factor_smooth.contDiffAt.mul (reg.comp point tail.contDiff.contDiffAt)

theorem totalValue_smoothAt {value : Space dim → ℝ} {point : Space ((dim+1)+1)}
    (reg : ContDiffAt ℝ ∞ value (tail (tail point))) : ContDiffAt ℝ ∞ (totalValue value) point :=
  ((firstValue_smoothAt reg).comp point tail.contDiff.contDiffAt).add head.contDiff.contDiffAt

theorem tail_join (height : ℝ) (vec : Space dim) : tail (join height vec) = vec := by ext; simp

theorem first_equation {value : Space dim → ℝ} {op : Space dim → Operator dim}
    {potential load : Space dim → ℝ} (base : ℝ) {point : Space (dim+1)}
    (reg : ContDiffAt ℝ ∞ value (tail point)) (opReg : ContDiffAt ℝ ∞ op (tail point))
    (potReg : DifferentiableAt ℝ potential (tail point))
    (eq : fieldDivergence (fun loc => op loc (gradient value loc)) (tail point) =
      potential (tail point) * value (tail point) - load (tail point)) :
    fieldDivergence (fun loc => firstOp base op potential loc (gradient (firstValue value) loc)) point =
      -(factor point * load (tail point)) := by
  let vert := fun loc : Space (dim+1) => (base - primitive loc * potential (tail loc)) * value (tail loc)
  let flux := fun loc => op loc (gradient value loc)
  have germ : (fun loc => firstOp base op potential loc (gradient (firstValue value) loc)) =ᶠ[𝓝 point]
      (fun loc => join (vert loc) (factor loc • flux (tail loc))) := by
    have near := (reg.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by decide)
    filter_upwards [tail.continuous.continuousAt.preimage_mem_nhds near] with loc good
    change ContDiffAt ℝ 1 value (tail loc) at good
    simp [firstOp, gradient_first (good.differentiableAt one_ne_zero), block_apply, tail_join, flux, vert]
  have fac : HasFDerivAt (factor (dim := dim)) head point := head.hasFDerivAt.const_add 1
  have prim := (head.hasFDerivAt (x := point)).add (((head.hasFDerivAt (x := point)).pow 2).mul_const (2 : ℝ)⁻¹)
  have der := (((prim.mul (potReg.hasFDerivAt.comp point tail.hasFDerivAt)).const_sub base).mul
    ((reg.differentiableAt (by simp)).hasFDerivAt.comp point tail.hasFDerivAt))
  have dvert : fderiv ℝ vert point (axis 0) = -(factor point * potential (tail point) * value (tail point)) := by
    change (fderiv ℝ _ point) _ = _
    rw [show fderiv ℝ vert point = _ from der.fderiv]
    simp [factor, head, axis]
    <;> ring
  have dv : DifferentiableAt ℝ vert point := der.differentiableAt
  rw [fieldDivergence_congr germ, divergence_join dv fac.differentiableAt
    ((opReg.clm_apply (gradient_smoothAt reg)).differentiableAt (by simp))
    (fun index => by rw [fac.fderiv]; simp [head, axis]), dvert]
  change _ + factor point * fieldDivergence (fun loc => op loc (gradient value loc)) (tail point) = _
  rw [eq]; ring

theorem total_equation {value : Space dim → ℝ} {op : Space dim → Operator dim}
    {potential load : Space dim → ℝ} (base : ℝ) {point : Space ((dim+1)+1)}
    (reg : ContDiffAt ℝ ∞ value (tail (tail point))) (opReg : ContDiff ℝ ∞ op)
    (potReg : ContDiff ℝ ∞ potential) (loadReg : ContDiff ℝ ∞ load)
    (eq : fieldDivergence (fun loc => op loc (gradient value loc)) (tail (tail point)) =
      potential (tail (tail point)) * value (tail (tail point)) - load (tail (tail point))) :
    fieldDivergence (fun loc => totalOp base op potential load loc (gradient (totalValue value) loc)) point = 0 := by
  let vert := fun loc : Space ((dim+1)+1) => base + loc 0 * factor (tail loc) * load (tail (tail loc))
  let flux := fun loc => firstOp base op potential loc (gradient (firstValue value) loc)
  have firstReg := firstValue_smoothAt reg
  have germ : (fun loc => totalOp base op potential load loc (gradient (totalValue value) loc)) =ᶠ[𝓝 point]
      (fun loc => join (vert loc) ((1 : ℝ) • flux (tail loc))) := by
    have near := (firstReg.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by decide)
    filter_upwards [tail.continuous.continuousAt.preimage_mem_nhds near] with loc good
    change ContDiffAt ℝ 1 (firstValue value) (tail loc) at good
    simp [totalValue, totalOp, gradient_liftValue (good.differentiableAt one_ne_zero), block_apply, tail_join, flux, vert]
  have opr : ContDiff ℝ ∞ (firstOp base op potential) := by
    unfold firstOp block primitive
    exact ((contDiff_const.sub ((head.contDiff.add ((head.contDiff.pow 2).mul contDiff_const)).mul
      (potReg.comp tail.contDiff))).smul contDiff_const).add (horizontalMap.contDiff.comp (opReg.comp tail.contDiff))
  have dvert := (((head.hasFDerivAt.mul ((factor_smooth.differentiable (by simp) _).hasFDerivAt.comp point tail.hasFDerivAt)).mul
    (((loadReg.differentiable (by simp) _).hasFDerivAt.comp (tail point) tail.hasFDerivAt).comp point tail.hasFDerivAt)).const_add base)
  rw [fieldDivergence_congr germ, divergence_join (vertical := vert) (field := flux) dvert.differentiableAt (differentiableAt_const 1)
    ((opr.contDiffAt.clm_apply (gradient_smoothAt firstReg)).differentiableAt (by simp)) (by simp), one_mul]
  change fderiv ℝ vert point (axis 0) + fieldDivergence _ (tail point) = 0
  rw [show fderiv ℝ vert point = _ from dvert.fderiv, first_equation base reg opReg.contDiffAt
    (potReg.differentiable (by simp) _) eq]
  simp [head, axis] <;> ring

end Cartan.WeakTracePotentialLift
