import Cartan.Lib.AxialLinkGramUpdate
import Cartan.Lib.PhysicalJetLinearization
import Cartan.Lib.AngularScalarAreaJet
import Cartan.Lib.CurveSecondDerivatives

noncomputable section

open Set Filter InnerProductSpace
open scoped Topology InnerProductSpace ContDiff

namespace Cartan.TransverseSlopeGramHessian

open DivergenceJets

abbrev Frame (dim amb : ℕ) := (Space dim →L[ℝ] Space amb) × Space amb

variable {dim amb : ℕ}

def independent (frame : Frame dim amb) :=
  Function.Injective (fun arg : Space dim × ℝ => frame.1 arg.1 + arg.2 • frame.2)

def tangent (frame : Frame dim amb) (slope : Fin dim → ℝ) (index : Fin dim) :=
  frame.1 (axis index) + slope index • frame.2

def area (frame : Frame dim amb) (slope : Space dim) := Real.sqrt (Matrix.gram ℝ (tangent frame slope)).det

theorem gram_posDef {frame : Frame dim amb} (rank : independent frame) (shift : Fin dim → ℝ) :
    (Matrix.gram ℝ (tangent frame shift)).PosDef := by
  apply Matrix.posDef_gram_of_linearIndependent
  rw [Fintype.linearIndependent_iff]
  intro weights zero index
  let vec : Space dim := WithLp.toLp 2 weights
  have expand : ∑ col, weights col • axis col = vec := by
    simpa [axis, vec] using (EuclideanSpace.basisFun (Fin dim) ℝ).sum_repr vec
  have cancel : frame.1 vec + (∑ col, weights col * shift col) • frame.2 = 0 := by
    simpa only [tangent, smul_add, smul_smul, Finset.sum_add_distrib, ← Finset.sum_smul,
      ← map_smul, ← map_sum, expand] using zero
  have pairEq : (vec, ∑ col, weights col * shift col) = (0, 0) :=
    rank (by simpa using cancel)
  exact congrArg (fun value : Space dim => value index) (Prod.mk.inj pairEq).1

theorem smooth_area {frame : Frame dim amb} (rank : independent frame) (slope : Space dim) :
    ContDiffAt ℝ ∞ (Function.uncurry (@area dim amb)) (frame, slope) := by
  let row := fun (index : Fin dim) (arg : Frame dim amb × Space dim) => tangent arg.1 arg.2 index
  have rowReg (index : Fin dim) : ContDiff ℝ ∞ (row index) := by
    dsimp [row, tangent]
    fun_prop
  have detReg : ContDiffAt ℝ ∞ (fun arg => (Matrix.gram ℝ (fun index => row index arg)).det) (frame,slope) := by
    simp only [Matrix.det_apply, Matrix.gram_apply]
    have entries (first second : Fin dim) : ContDiffAt ℝ ∞ (fun arg => ⟪row first arg, row second arg⟫_ℝ) (frame,slope) :=
      (rowReg first).contDiffAt.inner ℝ (rowReg second).contDiffAt
    fun_prop (disch := apply entries)
  exact detReg.sqrt (gram_posDef rank slope).det_pos.ne'

private def pairing (matrix : Matrix (Fin dim) (Fin dim) ℝ) (left right : Fin dim → ℝ) :=
  ∑ row, ∑ col, matrix row col * (left col * right row)

private theorem pairing_pos {matrix : Matrix (Fin dim) (Fin dim) ℝ} (positive : matrix.PosDef)
    {vec : Space dim} (nonzero : vec ≠ 0) : 0 < pairing matrix vec vec := by
  have coordNe : vec.ofLp ≠ 0 := fun eq => nonzero (WithLp.ofLp_injective 2 eq)
  have test := positive.dotProduct_mulVec_pos coordNe
  simpa [pairing, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc] using test

private theorem line_pairing (matrix : Matrix (Fin dim) (Fin dim) ℝ) (base speed : Fin dim → ℝ) (time : ℝ) :
    pairing matrix (fun index => base index + time * speed index) (fun index => base index + time * speed index) =
      pairing matrix base base + time * (pairing matrix base speed + pairing matrix speed base) +
        time ^ 2 * pairing matrix speed speed := by
  simp only [pairing, mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro row _
  apply Finset.sum_congr rfl
  intro col _
  ring

private theorem normal_form {frame : Frame dim amb} (rank : independent frame) (unit : ⟪frame.2, frame.2⟫_ℝ = 1) :
    ∃ (matrix : Matrix (Fin dim) (Fin dim) ℝ) (offset : Fin dim → ℝ) (scale : ℝ), matrix.PosDef ∧ 0 < scale ∧
      ∀ slope : Space dim, (Matrix.gram ℝ (tangent frame slope)).det =
        scale * (1 + pairing matrix (fun index => offset index + slope index) (fun index => offset index + slope index)) := by
  let offset := fun index => ⟪frame.1 (axis index), frame.2⟫_ℝ
  let gram := Matrix.gram ℝ (tangent frame fun index => -offset index)
  have pos : gram.PosDef := gram_posDef rank _
  refine ⟨gram⁻¹, offset, gram.det, pos.inv, pos.det_pos, ?_⟩
  intro slope
  let shift := fun index => offset index + slope index
  have entry : Matrix.gram ℝ (tangent frame slope) = Matrix.of (fun row col =>
      gram row col + 1 * shift row * shift col) := by
    ext row col
    simp only [Matrix.of_apply, gram, Matrix.gram_apply, tangent, shift, offset, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, unit, real_inner_comm frame.2 (frame.1 (axis col)),
      real_inner_comm frame.2 (frame.1 (axis row))]
    ring
  rw [entry, AxialLinkJacobian.det_rank_one_metric _ (isUnit_iff_ne_zero.mpr pos.det_pos.ne')]
  simp only [pairing, one_mul, shift]

private theorem sqrt_poly_strict {constant linear leading : ℝ} (lead : 0 < leading)
    (positive : ∀ time : ℝ, 0 < constant + time * linear + time ^ 2 * leading) :
    ∃ accel : ℝ, 0 < accel ∧ ∃ rate : ℝ,
      Variation.Jet (fun time : ℝ => Real.sqrt (constant + time * linear + time ^ 2 * leading))
        (Real.sqrt constant) rate accel := by
  have initial : 0 < constant := by simpa using positive 0
  have disc : 0 < 4 * constant * leading - linear ^ 2 := by
    have extremal := positive (-linear / (2 * leading))
    field_simp [lead.ne'] at extremal
    nlinarith
  have quadratic : Variation.Jet (fun time : ℝ => constant + time * linear + time ^ 2 * leading)
      constant linear (2 * leading) := by
    have rule := ((Variation.Jet.const constant).add (Variation.Jet.id.mul (Variation.Jet.const linear))).add
      ((Variation.Jet.id.mul Variation.Jet.id).mul (Variation.Jet.const leading))
    simpa [pow_two, two_mul] using rule
  have rule := quadratic.sqrt initial
  refine ⟨_, ?_, _, rule⟩
  have root := Real.sqrt_pos.mpr initial
  field_simp [root.ne']
  nlinarith [Real.sq_sqrt initial.le, mul_pos root disc]

theorem hessian_pos {frame : Frame dim amb} (rank : independent frame) (unit : ⟪frame.2, frame.2⟫_ℝ = 1)
    (slope : Space dim) {direction : Space dim} (nonzero : direction ≠ 0) :
    0 < fderiv ℝ (fderiv ℝ (area frame)) slope direction direction := by
  obtain ⟨matrix, offset, scale, pos, scalePos, form⟩ := normal_form rank unit
  let base := fun index => offset index + slope index
  let constant := scale * (1 + pairing matrix base base)
  let linear := scale * (pairing matrix base direction + pairing matrix direction base)
  let leading := scale * pairing matrix direction direction
  have poly (time : ℝ) : (Matrix.gram ℝ (tangent frame ((slope + time • direction : Space dim).ofLp))).det =
      constant + time * linear + time ^ 2 * leading := by
    rw [form (slope + time • direction)]
    have move : (fun index => offset index + (slope + time • direction) index) =
        (fun index => base index + time * direction index) := by ext index; simp [base, add_assoc]
    rw [move, line_pairing]
    dsimp only [constant, linear, leading]
    ring
  obtain ⟨accel, accelPos, _, rule⟩ := sqrt_poly_strict (mul_pos scalePos (pairing_pos pos nonzero))
    (fun time => (poly time) ▸ (gram_posDef rank _).det_pos)
  have lineEq : (fun time : ℝ => area frame (slope + time • direction)) =
      (fun time : ℝ => √(constant + time * linear + time ^ 2 * leading)) := by
    funext time
    exact congrArg Real.sqrt (poly time)
  rw [← lineEq] at rule
  have reg : ContDiffAt ℝ 2 (area frame) slope :=
    ((smooth_area rank slope).of_le (by decide)).comp slope (contDiffAt_const.prodMk contDiffAt_id)
  have line := Calculus.line_second' (area frame) slope direction reg
  have same : (fun time : ℝ => fderiv ℝ (area frame) (slope + time • direction) direction) =ᶠ[𝓝 0]
      deriv (fun time : ℝ => area frame (slope + time • direction)) := line.1.mono fun _ ht => ht.deriv.symm
  rwa [line.2.unique (rule.hasDerivAt_deriv.congr_of_eventuallyEq same)]

end Cartan.TransverseSlopeGramHessian
