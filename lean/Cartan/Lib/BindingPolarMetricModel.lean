import Cartan.Lib.FoldedBindingCollar

noncomputable section

open Set Filter Matrix
open scoped Topology ContDiff InnerProductSpace

namespace Cartan.BindingPolarMetricModel

set_option backward.isDefEq.respectTransparency false

open FoldedBindingCollar

abbrev Site := ℝ × ℝ × ℝ

def angular {param sectionMap} (polar : PolarFrame param sectionMap) (site : Site) : Vec 3 :=
  Real.cos site.2.2 • polar.point (site.1, site.2.1) +
    Real.sin site.2.2 • polar.normal (site.1, site.2.1)

def directions (radial : ℝ) : Fin 3 → Site :=
  ![(-radial * (1 - radial ^ 2), 0, 0), (0, 1, 0), (0, 0, 1)]

def column {param sectionMap} (polar : PolarFrame param sectionMap) (site : Site) (index : Fin 3) :=
  fderiv ℝ (angular polar) site (directions site.1 index)

def gram {param sectionMap} (polar : PolarFrame param sectionMap) (site : Site) : SqMat 3 :=
  Matrix.of fun row col => ⟪column polar site row, column polar site col⟫_ℝ +
    if row = 0 ∧ col = 0 then 1 - site.1 ^ 2 else 0

theorem angular_smooth {param sectionMap} (polar : PolarFrame param sectionMap) {site : Site}
    (radial : site.1 ∈ Icc 0 polar.width) (label : site.2.1 ∈ Icc 0 (Real.pi / 6)) :
    ContDiffAt ℝ ∞ (angular polar) site := by
  have proj : ContDiffAt ℝ ∞ (fun arg : Site => (arg.1, arg.2.1)) site := by fun_prop
  exact ((by fun_prop : ContDiffAt ℝ ∞ (fun arg : Site => Real.cos arg.2.2) site).smul
    ((polar.point_smooth _ radial _ label).comp site proj)).add
    ((by fun_prop : ContDiffAt ℝ ∞ (fun arg : Site => Real.sin arg.2.2) site).smul
      ((polar.normal_smooth _ radial _ label).comp site proj))

theorem gram_continuous {param sectionMap} (polar : PolarFrame param sectionMap) {site : Site}
    (radial : site.1 ∈ Icc 0 polar.width) (label : site.2.1 ∈ Icc 0 (Real.pi / 6)) :
    ContinuousAt (gram polar) site := by
  have differential := (angular_smooth polar radial label).continuousAt_fderiv (by simp)
  have hc (idx : Fin 3) : ContinuousAt (fun arg => column polar arg idx) site := by
    apply differential.clm_apply
    fin_cases idx <;> simp [directions] <;> fun_prop
  apply continuousAt_pi.mpr
  intro row
  apply continuousAt_pi.mpr
  intro col
  exact ((hc row).inner (hc col)).add (by split_ifs <;> fun_prop)

def limitAngular (label height : ℝ) : Vec 3 :=
  !₂[Real.cos height * Real.cos label, Real.cos height * Real.sin label, Real.sin height]

theorem angular_zero {param sectionMap} (polar : PolarFrame param sectionMap) {label : ℝ}
    (labelMem : label ∈ Icc 0 (Real.pi / 6)) (height : ℝ) :
    angular polar (0, label, height) = limitAngular label height := by
  obtain ⟨hp, hn⟩ := polar.limit_frame _ labelMem
  simp only [angular, hp, hn]
  ext index
  fin_cases index <;> simp [limitAngular]

theorem hasDerivAt_vector {size : ℕ} {field : ℝ → Vec size} {value : Vec size} {arg : ℝ}
    (coords : ∀ index, HasDerivAt (fun val => field val index) (value index) arg) :
    HasDerivAt field value arg :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin size => ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
    arg (hasDerivAt_pi.mpr coords)

def limitLabel (label height : ℝ) : Vec 3 :=
  !₂[Real.cos height * -Real.sin label, Real.cos height * Real.cos label, 0]

def limitHeight (label height : ℝ) : Vec 3 :=
  !₂[-Real.sin height * Real.cos label, -Real.sin height * Real.sin label, Real.cos height]

theorem limit_label_deriv (label height : ℝ) :
    HasDerivAt (fun angle => limitAngular angle height) (limitLabel label height) label := by
  apply hasDerivAt_vector
  intro index
  fin_cases index
  · exact (Real.hasDerivAt_cos label).const_mul _
  · exact (Real.hasDerivAt_sin label).const_mul _
  · exact hasDerivAt_const _ _

theorem limit_height_deriv (label height : ℝ) :
    HasDerivAt (limitAngular label) (limitHeight label height) height := by
  apply hasDerivAt_vector
  intro index
  fin_cases index
  · exact (Real.hasDerivAt_cos height).mul_const _
  · exact (Real.hasDerivAt_cos height).mul_const _
  · exact Real.hasDerivAt_sin height

theorem columns_zero {param sectionMap} (polar : PolarFrame param sectionMap) {label : ℝ}
    (labelMem : label ∈ Icc 0 (Real.pi / 6)) (height : ℝ) :
    column polar (0, label, height) = ![0, limitLabel label height, limitHeight label height] := by
  have diff := (angular_smooth polar (site := (0, label, height)) ⟨le_rfl, polar.positive.le⟩
    labelMem).differentiableAt (by simp)
  funext idx
  fin_cases idx
  · simp only [column, directions, Matrix.cons_val_zero, neg_zero, zero_mul]
    exact map_zero _
  · have line := diff.hasFDerivAt.comp_hasDerivAt (f := fun arg : ℝ => (0, arg, height)) label ((hasDerivAt_const label (0 : ℝ)).prodMk
      ((hasDerivAt_id label).prodMk (hasDerivAt_const label height)))
    have within := (limit_label_deriv label height).hasDerivWithinAt.congr_of_mem
      (fun arg mem => angular_zero polar mem height) labelMem
    have unique := uniqueDiffOn_Icc (show 0 < Real.pi / 6 by positivity) _ labelMem
    exact (line.hasDerivWithinAt.derivWithin unique).symm.trans (within.derivWithin unique)
  · have line := diff.hasFDerivAt.comp_hasDerivAt (f := fun arg : ℝ => (0, label, arg)) height ((hasDerivAt_const height (0 : ℝ)).prodMk
      ((hasDerivAt_const height label).prodMk (hasDerivAt_id height)))
    have same : (fun arg => angular polar (0, label, arg)) = limitAngular label :=
      funext (angular_zero polar labelMem)
    have hder : HasDerivAt (fun arg => angular polar (0, label, arg)) (limitHeight label height) height := by
      rw [same]
      exact limit_height_deriv label height
    exact line.unique hder

theorem gram_zero {param sectionMap} (polar : PolarFrame param sectionMap) {label : ℝ}
    (labelMem : label ∈ Icc 0 (Real.pi / 6)) (height : ℝ) :
    gram polar (0, label, height) = diagonal ![1, Real.cos height ^ 2, 1] := by
  ext row col
  simp only [gram, Matrix.of_apply, columns_zero polar labelMem height]
  fin_cases row <;> fin_cases col <;> rw [EuclideanSpace.inner_eq_star_dotProduct] <;>
    simp [Matrix.diagonal, limitLabel, limitHeight,
      dotProduct, Fin.sum_univ_succ] <;>
    nlinarith [Real.sin_sq_add_cos_sq label, Real.sin_sq_add_cos_sq height,
      congrArg (fun val => Real.cos height ^ 2 * val) (Real.sin_sq_add_cos_sq label),
      congrArg (fun val => Real.sin height ^ 2 * val) (Real.sin_sq_add_cos_sq label)]

end Cartan.BindingPolarMetricModel
