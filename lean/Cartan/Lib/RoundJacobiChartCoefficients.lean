import Cartan.Lib.RoundSignedJacobiFiniteJetFlux

noncomputable section

open Set Topology
open scoped InnerProductSpace ContDiff Matrix

namespace Cartan.RoundJacobiChartCoefficients

open Round GaussianSection RoundJacobiChartDivergence

variable {dim amb : ℕ} {chart : Vec dim → Vec amb} {base : Vec dim}

theorem density_positive (positive : 0 < (metric chart base).det) : 0 < gaussDensity chart base :=
  mul_pos (Real.exp_pos _) (Real.sqrt_pos.mpr positive)

theorem principal_positive {chart : Vec dim → Vec (dim + 2)} (positive : 0 < (metric chart base).det) {vector : Vec dim} (nonzero : vector ≠ 0) :
    0 < inner ℝ (principal chart base vector) vector := by
  have gram : (metric chart base).PosSemidef := Matrix.posSemidef_gram (𝕜 := ℝ) (first chart base)
  have definite := (gram.posDef_iff_det_ne_zero.mpr positive.ne').inv
  have vectorNonzero : WithLp.ofLp vector ≠ 0 := fun equal => nonzero (WithLp.ofLp_injective 2 equal)
  rw [real_inner_comm, principal, smul_apply, real_inner_smul_right, Matrix.inner_toEuclideanCLM]
  exact mul_pos (density_positive positive) (by simpa using definite.dotProduct_mulVec_pos vectorNonzero)

theorem principal_symmetric (chart : Vec dim → Vec (dim + 2)) (base left right : Vec dim) :
    inner ℝ (principal chart base left) right = inner ℝ left (principal chart base right) := by
  rw [real_inner_comm right (principal chart base left)]
  simp only [principal, smul_apply, real_inner_smul_right, Matrix.inner_toEuclideanCLM]
  congr 1
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro row _
  apply Finset.sum_congr rfl
  intro col _
  rw [NormalTube.metric_inv_symm chart base col row]
  ring

theorem first_smooth {Target : Type*} [NormedAddCommGroup Target] [NormedSpace ℝ Target]
    {field : Vec dim → Target} (regular : ContDiffAt ℝ ∞ field base) (index : Fin dim) :
    ContDiffAt ℝ ∞ (fun site => first field site index) base :=
  (regular.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem metric_entry_smooth (regular : ContDiffAt ℝ ∞ chart base) (row col : Fin dim) :
    ContDiffAt ℝ ∞ (fun site => metric chart site row col) base :=
  (first_smooth regular row).inner ℝ (first_smooth regular col)

theorem density_smooth (regular : ContDiffAt ℝ ∞ chart base) (positive : 0 < (metric chart base).det) :
    ContDiffAt ℝ ∞ (gaussDensity chart) base :=
  ((regular.norm_sq ℝ).neg.div_const 2).exp.mul
    ((Angular.contDiffAt_coordinateDet (metric_entry_smooth regular)).sqrt positive.ne')

theorem principal_smooth {chart : Vec dim → Vec (dim + 2)} (regular : ContDiffAt ℝ ∞ chart base) (positive : 0 < (metric chart base).det) :
    ContDiffAt ℝ ∞ (principal chart) base := by
  let encode : (Fin dim → Fin dim → ℝ) →ₗ[ℝ] Vec dim →L[ℝ] Vec dim :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin dim)).toAlgEquiv.toLinearEquiv.toLinearMap
  have entries : ContDiffAt ℝ ∞ (fun site row col => (metric chart site)⁻¹ row col) base :=
    contDiffAt_pi.mpr fun row => contDiffAt_pi.mpr fun col =>
      Angular.contDiffAt_coordinateInv (metric_entry_smooth regular) positive.ne' row col
  exact (density_smooth regular positive).smul (encode.toContinuousLinearMap.contDiff.contDiffAt.comp base entries)

def potential (chart : Vec dim → Vec amb) (normal : Vec amb → Vec amb) (force : Vec amb → ℝ) (time : ℝ)
    (site : Vec dim) : ℝ :=
  let shapeMap := shape chart site (normal (chart site))
  (shapeMap * shapeMap).trace + dim - (1 - time) * fderiv ℝ force (chart site) (normal (chart site))

theorem potential_smooth {normal : Vec amb → Vec amb} {force : Vec amb → ℝ} (time : ℝ)
    (chartRegular : ContDiffAt ℝ ∞ chart base) (normalRegular : ContDiffAt ℝ ∞ (normal ∘ chart) base)
    (forceRegular : ContDiff ℝ ∞ force) (positive : 0 < (metric chart base).det) :
    ContDiffAt ℝ ∞ (potential chart normal force time) base := by
  have shapeReg (row col : Fin dim) : ContDiffAt ℝ ∞ (fun site => shape chart site (normal (chart site)) row col) base := by
    simp only [shape, Matrix.mul_apply, secondForm]
    apply ContDiffAt.sum
    intro index _
    exact (Angular.contDiffAt_coordinateInv (metric_entry_smooth chartRegular) positive.ne' row index).mul
      ((first_smooth (first_smooth chartRegular col) index).inner ℝ normalRegular)
  have squareTrace : ContDiffAt ℝ ∞ (fun site => let shapeMap := shape chart site (normal (chart site));
      (shapeMap * shapeMap).trace) base := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact ContDiffAt.sum fun row _ => ContDiffAt.sum fun col _ => (shapeReg row col).mul (shapeReg col row)
  exact (squareTrace.add contDiffAt_const).sub (contDiffAt_const.mul
    (((forceRegular.contDiffAt.fderiv_right (m := ∞) (by simp)).comp base chartRegular).clm_apply normalRegular))

end Cartan.RoundJacobiChartCoefficients
