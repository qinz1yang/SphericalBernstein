import Cartan.Lib.RoundJacobiChartDivergence
import Cartan.Lib.SmoothBallSchauderSupremum

noncomputable section

open Set InnerProductSpace
open scoped ContDiff Matrix Matrix.Norms.Elementwise

namespace Cartan.RoundJacobiSchauderCoefficients

open Round GaussianSection RoundJacobiChartDivergence

variable {dim : ℕ} {carrier : Set (Space (dim + 2))} {normal : Space (dim + 2) → Space (dim + 2)}
  {chart : Space dim → Space (dim + 2)} {domain : Set (Space dim)}

theorem density_smooth (geometry : NormalTube.IsNormalChart carrier normal chart domain) :
    ContDiffOn ℝ ∞ (gaussDensity chart) domain := by
  intro point mem
  exact (contDiffAt_infty.mpr fun order => contDiffAt_gaussDensity (m := order)
    ((geometry.contDiffAt_X mem).of_le (by simp)) (Angular.metric_det_pos (geometry.injective_fderiv mem))).contDiffWithinAt

private theorem inv_smooth (geometry : NormalTube.IsNormalChart carrier normal chart domain)
    {point : Space dim} (mem : point ∈ domain) (row col : Fin dim) :
    ContDiffAt ℝ ∞ (fun pos => (metric chart pos)⁻¹ row col) point :=
  contDiffAt_infty.mpr fun order => contDiffAt_metric_inv_entry (m := order)
    ((geometry.contDiffAt_X mem).of_le (by simp)) (Angular.metric_det_pos (geometry.injective_fderiv mem)) row col

theorem principal_smooth (geometry : NormalTube.IsNormalChart carrier normal chart domain) :
    ContDiffOn ℝ ∞ (principal chart) domain := by
  let encode : Square dim →L[ℝ] (Space dim →L[ℝ] Space dim) :=
    (Matrix.toEuclideanCLM (n := Fin dim) (𝕜 := ℝ)).toAlgEquiv.toLinearEquiv.toLinearMap.toContinuousLinearMap
  intro point mem
  have invReg : ContDiffAt ℝ ∞ (fun pos => (metric chart pos)⁻¹) point :=
    contDiffAt_pi.mpr fun row => contDiffAt_pi.mpr fun col => inv_smooth geometry mem row col
  exact (((density_smooth geometry).contDiffAt (geometry.isOpen.mem_nhds mem)).smul
    (encode.contDiff.contDiffAt.comp point invReg)).contDiffWithinAt

theorem principal_symmetric (chart : Space dim → Space (dim + 2)) (point left right : Space dim) :
    inner ℝ (principal chart point left) right = inner ℝ left (principal chart point right) := by
  simp only [principal, smul_apply, real_inner_smul_left, real_inner_smul_right]
  congr 1
  rw [real_inner_comm, Matrix.inner_toEuclideanCLM, Matrix.inner_toEuclideanCLM]
  have same : ((metric chart point)⁻¹)ᵀ = (metric chart point)⁻¹ :=
    Matrix.ext fun row col => NormalTube.metric_inv_symm chart point col row
  simpa only [same] using Matrix.dotProduct_transpose_mulVec (metric chart point)⁻¹ right.ofLp left.ofLp

theorem principal_positive (geometry : NormalTube.IsNormalChart carrier normal chart domain)
    {point : Space dim} (mem : point ∈ domain) {vec : Space dim} (nonzero : vec ≠ 0) :
    0 < inner ℝ (principal chart point vec) vec := by
  have det := Angular.metric_det_pos (geometry.injective_fderiv mem)
  have gram : (metric chart point).PosSemidef := Matrix.posSemidef_gram ℝ (first chart point)
  have definite := (gram.posDef_iff_det_ne_zero.mpr det.ne').inv
  rw [principal, smul_apply, real_inner_smul_left, real_inner_comm, Matrix.inner_toEuclideanCLM]
  apply mul_pos (mul_pos (Real.exp_pos _) (Real.sqrt_pos.mpr det))
  have notZero : vec.ofLp ≠ 0 := fun equal => nonzero (by ext index; exact congrFun equal index)
  simpa only [star_trivial] using definite.dotProduct_mulVec_pos notZero

def potential (chart : Space dim → Space (dim + 2)) (normal : Space (dim + 2) → Space (dim + 2))
    (force : Space (dim + 2) → ℝ) (clock : ℝ) (point : Space dim) : ℝ :=
  let curv := shape chart point (normal (chart point))
  gaussDensity chart point * ((1 - clock) * fderiv ℝ force (chart point) (normal (chart point)) -
    ((curv * curv).trace + dim))

theorem potential_smooth (geometry : NormalTube.IsNormalChart carrier normal chart domain)
    {force : Space (dim + 2) → ℝ} (forceReg : ContDiff ℝ ∞ force) (clock : ℝ) :
    ContDiffOn ℝ ∞ (potential chart normal force clock) domain := by
  intro point mem
  have chartReg := geometry.contDiffAt_X mem
  have normalReg := geometry.contDiffAt_N mem
  have curvReg (row col : Fin dim) : ContDiffAt ℝ ∞ (fun pos => shape chart pos (normal (chart pos)) row col) point := by
    simp only [shape, Matrix.mul_apply, secondForm]
    apply ContDiffAt.sum (s := Finset.univ)
    intro index _
    apply (inv_smooth geometry mem row index).mul
    have columnReg : ContDiffAt ℝ ∞ (fun pos => first chart pos col) point :=
      (chartReg.fderiv_right (by simp)).clm_apply contDiffAt_const
    exact ((columnReg.fderiv_right (by simp)).clm_apply contDiffAt_const).inner ℝ normalReg
  apply ContDiffAt.contDiffWithinAt
  apply ((density_smooth geometry).contDiffAt (geometry.isOpen.mem_nhds mem)).mul
  apply ContDiffAt.sub
  · exact contDiffAt_const.mul (((forceReg.fderiv_right (by simp)).contDiffAt.comp _ chartReg).clm_apply normalReg)
  · apply ContDiffAt.add _ contDiffAt_const
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact ContDiffAt.sum (s := Finset.univ) fun row _ => ContDiffAt.sum (s := Finset.univ) fun col _ =>
      (curvReg row col).mul (curvReg col row)

theorem residual_eq (geometry : NormalTube.IsNormalChart carrier normal chart domain) {height : Space dim → ℝ}
    (smooth : ContDiffOn ℝ ∞ height domain) (force : Space (dim + 2) → ℝ) (clock : ℝ)
    {point : Space dim} (inside : point ∈ domain) :
    SmoothBallSchauderSupremum.residual (principal chart) (potential chart normal force clock) height point =
      -(gaussDensity chart point) * (jacobi chart point (normal (chart point)) height -
        (1 - clock) * fderiv ℝ force (chart point) (height point • normal (chart point))) := by
  rw [SmoothBallSchauderSupremum.residual, divergence_gradient geometry smooth inside]
  simp only [potential, jacobi, map_smul, smul_eq_mul]
  ring

end Cartan.RoundJacobiSchauderCoefficients
