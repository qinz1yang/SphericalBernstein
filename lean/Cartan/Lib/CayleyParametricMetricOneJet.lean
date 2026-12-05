import Cartan.Lib.FoldedParametricContactDensity
import Cartan.Lib.FoldedInvariantTubeJetMetric

noncomputable section

open Function Filter Topology Matrix
open scoped ContDiff InnerProductSpace Matrix.Norms.Frobenius

namespace Cartan.CayleyParametricMetricOneJet

open BindingCayleyColumns FoldedInvariantTubeJetMetric FoldedHessianMeridianJet

variable {Base Value : Type*} [NormedAddCommGroup Base] [NormedSpace ℝ Base]
  [NormedAddCommGroup Value] [NormedSpace ℝ Value]

private theorem matrix_regular {dim : ℕ} {order : WithTop ℕ∞} {field : Base → SqMat dim} {pos : Base}
    (hs : ∀ row col, ContDiffAt ℝ order (fun arg => field arg row col) pos) : ContDiffAt ℝ order field pos := by
  let pack : (Fin dim → Fin dim → ℝ) →L[ℝ] SqMat dim := (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap
  exact pack.contDiff.contDiffAt.comp (f := fun arg row col => field arg row col) pos (contDiffAt_pi.mpr fun row => contDiffAt_pi.mpr (hs row))

theorem partial_joint {size order : ℕ} {field : Base × Coords size → Value} {site : Base × Coords size}
    (smooth : ContDiffAt ℝ ((order : WithTop ℕ∞) + 1) field site) (axis : Fin size) :
    ContDiffAt ℝ order (fun pos : Base × Coords size => coordinateDeriv (fun q => field (pos.1,q)) pos.2 axis) site := by
  let vec : Base × Coords size := (0,Pi.single axis 1)
  apply (smooth.fderiv_right_succ.clm_apply (contDiffAt_const (c := vec))).congr_of_eventuallyEq
  filter_upwards [smooth.eventually (by simp)] with pos regular
  have path := hasDerivAt_update pos.2 axis (pos.2 axis)
  have hd := regular.differentiableAt (by simp) |>.hasFDerivAt.comp_hasDerivAt_of_eq (pos.2 axis)
    ((hasDerivAt_const (pos.2 axis) pos.1).prodMk path) (by simp)
  exact hd.deriv

theorem chart_joint {field : Base × Site → Vec 3} {base : Base} {pos : Triple}
    (smooth : ContDiffAt ℝ 6 field (base,pos 0,pos 1))
    (frame : FoldedParametricContactDensity.regularFrame field (base,pos 0,pos 1)) :
    ContDiffAt ℝ 2 (fun arg : Base × Coords 6 => tubeChart (fiberField field arg.1) arg.2) (base,full pos) := by
  let origin := (base,full pos)
  let project := fun arg : Base × Coords 6 => (arg.1,arg.2 0,arg.2 1)
  have pr : ContDiffAt ℝ 2 project origin := by dsimp [project]; fun_prop
  let ray := fun arg : Base × Coords 6 => parallelSlice (fiberField field arg.1) (arg.2 0) (arg.2 1) (arg.2 2)
  have hangle : ContDiffAt ℝ 2 (fun arg : Base × Coords 6 => arg.2 2) origin := by fun_prop
  have pray : ContDiffAt ℝ 2 ray origin := (hangle.cos.smul ((smooth.of_le (by decide)).comp (f := project) origin pr)).add
    (hangle.sin.smul (((FoldedParametricContactDensity.normal_regular smooth frame).of_le (by decide)).comp (f := project) origin pr))
  let rot := fun arg : Base × Coords 6 => cayley (skewOf arg.2)
  have skew : ContDiffAt ℝ 2 (fun arg : Base × Coords 6 => skewOf arg.2) origin := by
    apply matrix_regular; intro i j
    fin_cases i <;> fin_cases j <;> simp [skewOf] <;> fun_prop
  have zero : skewOf origin.2 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [origin,full,BindingCayleyColumns.center,skewOf]
  have rotReg : ContDiffAt ℝ 2 rot origin := by
    apply (contDiffAt_const.add skew).mul
    simp only [Matrix.nonsing_inv_eq_ringInverse]
    apply ContDiffAt.comp (g := Ring.inverse) (f := fun arg => (1 : Mat) - skewOf arg.2) origin _ (contDiffAt_const.sub skew)
    simpa only [zero,sub_zero,Units.val_one] using (contDiffAt_ringInverse (𝕜 := ℝ) (n := 2) (1 : Matˣ))
  have diagReg : ContDiffAt ℝ 2 diagonalOf (ray origin) := by
    apply matrix_regular; intro i j
    fin_cases i <;> fin_cases j <;> simp [diagonalOf,frameMatrix] <;> fun_prop
  have tr := (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) ℝ ℝ).toLinearMap.toContinuousLinearMap.contDiff.contDiffAt.comp origin rotReg
  simp_rw [chart_observe]
  exact observe.contDiff.contDiffAt.comp origin (((rotReg.mul (diagReg.comp origin pray)).mul tr).prodMk
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt.comp origin pray))

theorem metric_joint {field : Base × Site → Vec 3} {base : Base} {pos : Triple} {param : ℝ} (hp : 0 < param)
    (smooth : ContDiffAt ℝ 6 field (base,pos 0,pos 1))
    (frame : FoldedParametricContactDensity.regularFrame field (base,pos 0,pos 1)) :
    ContDiffAt ℝ 1 (fun arg : Base × Coords 6 => tubeMetric (fiberField field arg.1) param arg.2) (base,full pos) := by
  have chart := chart_joint smooth frame
  apply matrix_regular; intro row col
  change ContDiffAt ℝ 1 (fun arg : Base × Coords 6 => ⟪_,_⟫_ℝ + if row = 0 ∧ col = 0 then (timeRate param (arg.2 0))⁻¹ ^ 2 else 0) _
  apply ((partial_joint (order := 1) chart row).inner ℝ (partial_joint (order := 1) chart col)).add
  split_ifs
  · unfold timeRate; fun_prop (disch := positivity)
  · exact contDiffAt_const

end Cartan.CayleyParametricMetricOneJet
