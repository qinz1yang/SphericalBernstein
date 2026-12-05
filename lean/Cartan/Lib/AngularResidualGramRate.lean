import Cartan.Lib.NormalMatrixInverse
import Cartan.Lib.AngularAreaRegularity
import Cartan.Lib.ReflectedAxialLift
import Cartan.Lib.NormalGraphJets

noncomputable section

open Filter Topology Matrix
open scoped ContDiff InnerProductSpace Matrix.Norms.Frobenius

namespace Cartan.AngularResidualGramRate

open Cartan.Round Cartan.Axial Cartan.NormalTube

variable {dim amb : ℕ}

theorem hasDerivAt_det_one_add (rate : Square dim) :
    HasDerivAt (fun time : ℝ => ((1 : Square dim) + time • rate).det) rate.trace 0 := by
  let tail := (Matrix.det (1 + (Polynomial.X : Polynomial ℝ) • rate.map Polynomial.C)).divX.divX
  have equal (time : ℝ) : ((1 : Square dim) + time • rate).det =
      1 + rate.trace * time + tail.eval time * time ^ 2 := Matrix.det_one_add_smul time rate
  rw [funext equal]
  simpa [Pi.add_def, Pi.mul_def, Pi.pow_def, id_def] using
    (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add ((hasDerivAt_id (0 : ℝ)).const_mul rate.trace)).add
      ((tail.hasDerivAt 0).mul ((hasDerivAt_id (0 : ℝ)).pow 2)))

theorem hasDerivAt_det {matrix : ℝ → Square dim} {rate : Square dim}
    (entries : ∀ row col, HasDerivAt (fun time => matrix time row col) (rate row col) 0)
    (unit : IsUnit (matrix 0).det) :
    HasDerivAt (fun time => (matrix time).det) ((matrix 0).det * ((matrix 0)⁻¹ * rate).trace) 0 := by
  let center := matrix 0
  let line := fun time : ℝ => center + time • rate
  have factor (time : ℝ) : (line time).det = center.det * ((1 : Square dim) + time • (center⁻¹ * rate)).det := by
    rw [← Matrix.det_mul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ unit, Matrix.one_mul]
  have lineDet : HasDerivAt (fun time => (line time).det) (center.det * (center⁻¹ * rate).trace) 0 := by
    rw [funext factor]; exact (hasDerivAt_det_one_add _).const_mul _
  have lineZero : line 0 = center := by simp [line]
  have lineDeriv : HasDerivAt line rate 0 := by
    apply hasDerivAt_matrix_of_entries
    intro row col
    change HasDerivAt (fun time : ℝ => center row col + time * rate row col) (rate row col) 0
    simpa only [id_eq, one_mul] using (((hasDerivAt_id (0 : ℝ)).mul_const (rate row col)).const_add (center row col))
  have differentiable : DifferentiableAt ℝ (fun value : Square dim => value.det) center := by
    apply (Angular.contDiffAt_coordinateDet (field := id) (order := 1) _).differentiableAt (by norm_num)
    intro row col; exact (entryCLM row col).contDiff.contDiffAt
  have derivative := differentiable.hasFDerivAt
  have atLine := (lineZero ▸ derivative : HasFDerivAt (fun value : Square dim => value.det) _ (line 0))
  have compare := (atLine.comp_hasDerivAt 0 lineDeriv).unique lineDet
  rw [lineZero] at compare
  exact (derivative.comp_hasDerivAt 0 (hasDerivAt_matrix_of_entries entries)).congr_deriv compare

def chartTrace (chart field : Space dim → Space amb) (base : Space dim) : ℝ :=
  ((metric chart base)⁻¹ * Matrix.of fun row col => ⟪first field base row, first chart base col⟫_ℝ).trace

theorem hasDerivAt_areaElement {moved : ℝ → Space dim → Space amb} {field : Space dim → Space amb}
    {base : Space dim} (velocity : ∀ idx, HasDerivAt (fun time => first (moved time) base idx)
      (first field base idx) 0) (positive : 0 < (metric (moved 0) base).det) :
    HasDerivAt (fun time => areaElement (moved time) base)
      (areaElement (moved 0) base * chartTrace (moved 0) field base) 0 := by
  let mixed : Square dim := Matrix.of fun row col => ⟪first field base row, first (moved 0) base col⟫_ℝ
  let gram := fun time => metric (moved time) base
  have entries (row col) : HasDerivAt (fun time => gram time row col) ((mixedᵀ + mixed) row col) 0 := by
    have deriv := (velocity row).inner ℝ (velocity col)
    change HasDerivAt (fun time => ⟪first (moved time) base row, first (moved time) base col⟫_ℝ) _ 0
    simpa only [mixed, Matrix.of_apply, Matrix.transpose_apply, Matrix.add_apply,
      real_inner_comm (first field base col)] using deriv
  have gramDeriv := hasDerivAt_det entries positive.ne'.isUnit
  have trace_transpose : ((gram 0)⁻¹ * mixedᵀ).trace = ((gram 0)⁻¹ * mixed).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_nonsing_inv, show (gram 0)ᵀ = gram 0 from metric_transpose _ _, Matrix.trace_mul_comm]
  apply (gramDeriv.sqrt positive.ne').congr_deriv
  rw [Matrix.mul_add, Matrix.trace_add, trace_transpose]
  change (gram 0).det * (_ + _) / (2 * √(gram 0).det) = √(gram 0).det * ((gram 0)⁻¹ * mixed).trace
  have root := Real.sq_sqrt positive.le
  change √(gram 0).det ^ 2 = _ at root
  apply (div_eq_iff (mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr positive).ne')).2
  linear_combination -2 * ((gram 0)⁻¹ * mixed).trace * root

end Cartan.AngularResidualGramRate
