import Cartan.Lib.SphereBoxAreaJets

noncomputable section

open scoped ContDiff InnerProductSpace

namespace Cartan.SphereBoxAreaJets

open OffBindingGraphBoxes

variable {dim : ℕ} (box : SphereBox dim) {jet : BoxJet dim}

theorem site_smooth : ContDiff ℝ ∞ (@site dim) := contDiff_fst.prodMk contDiff_snd.fst

theorem lift_smooth (index : Fin (dim + 4)) : ContDiff ℝ ∞ (fun arg : BoxJet dim => lift arg index) :=
  contDiff_const.prodMk ((EuclideanSpace.proj index : Base dim →L[ℝ] ℝ).contDiff.comp contDiff_snd.snd)

theorem tangent_smooth (mem : inside (site jet)) (index : Fin (dim + 4)) :
    ContDiffAt ℝ ∞ (fun arg => tangent box arg index) jet :=
  (((place_smooth box mem).fderiv_right (m := ∞) (by simp)).comp jet site_smooth.contDiffAt).clm_apply
    (lift_smooth index).contDiffAt

theorem gram_smooth (mem : inside (site jet)) (row col : Fin (dim + 4)) :
    ContDiffAt ℝ ∞ (fun arg => gram box arg row col) jet :=
  (tangent_smooth box mem row).inner ℝ (tangent_smooth box mem col)

theorem inverse_smooth (mem : inside (site jet)) (row col : Fin (dim + 4)) :
    ContDiffAt ℝ ∞ (fun arg => (gram box arg)⁻¹ row col) jet :=
  Angular.contDiffAt_coordinateInv (gram_smooth box mem) (gram_positive box mem).det_pos.ne' row col

theorem density_smooth (mem : inside (site jet)) : ContDiffAt ℝ ∞ (density box) jet :=
  (Angular.contDiffAt_coordinateDet (gram_smooth box mem)).sqrt (gram_positive box mem).det_pos.ne'

theorem flux_smooth (mem : inside (site jet)) : ContDiffAt ℝ ∞ (flux box) jet := by
  let family (arg : BoxJet dim) (slope : Base dim) := density box (arg.1, arg.2.1, slope)
  have joint : ContDiffAt ℝ ∞ (Function.uncurry family) (jet, jet.2.2) := by
    let reader (pair : BoxJet dim × Base dim) : BoxJet dim := (pair.1.1, pair.1.2.1, pair.2)
    have readReg : ContDiff ℝ ∞ reader := contDiff_fst.fst.prodMk (contDiff_fst.snd.fst.prodMk contDiff_snd)
    exact (density_smooth box (jet := reader (jet, jet.2.2)) mem).comp (jet, jet.2.2) readReg.contDiffAt
  exact (InnerProductSpace.toDual ℝ (Base dim)).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp jet
    (joint.fderiv (f := family) contDiffAt_snd.snd (by simp))

theorem along_smooth (mem : inside (site jet)) (index : Fin (dim + 4)) :
    ContDiffAt ℝ ∞ (fun arg => along box arg index) jet := by
  unfold along Matrix.mulVec dotProduct
  apply ContDiffAt.sum
  intro col _
  exact (inverse_smooth box mem index col).mul ((tangent_smooth box mem col).inner ℝ
    ((vertical_smooth box mem).comp jet site_smooth.contDiffAt))

theorem residual_smooth (mem : inside (site jet)) : ContDiffAt ℝ ∞ (residual box) jet :=
  ((vertical_smooth box mem).comp jet site_smooth.contDiffAt).sub (ContDiffAt.sum fun index _ =>
    (along_smooth box mem index).smul (tangent_smooth box mem index))

theorem drift_smooth (mem : inside (site jet)) : ContDiffAt ℝ ∞ (drift box) jet :=
  (density_smooth box mem).mul (ContDiffAt.sum fun row _ => ContDiffAt.sum fun col _ =>
    (inverse_smooth box mem row col).mul ((tangent_smooth box mem row).inner ℝ
      ((((vertical_smooth box mem).fderiv_right (m := ∞) (by simp)).comp jet site_smooth.contDiffAt).clm_apply
        (lift_smooth col).contDiffAt)))

theorem load_smooth {force : Ambient dim → ℝ} (forceReg : ContDiff ℝ ∞ force) (mem : inside (site jet)) :
    ContDiffAt ℝ ∞ (load box force) jet :=
  ((density_smooth box mem).mul ((residual_smooth box mem).norm ℝ (residual_ne box mem))).mul
    (forceReg.contDiffAt.comp jet ((place_smooth box mem).comp jet site_smooth.contDiffAt))

end Cartan.SphereBoxAreaJets
