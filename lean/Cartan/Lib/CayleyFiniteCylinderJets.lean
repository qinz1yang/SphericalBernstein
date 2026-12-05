import Cartan.Lib.CylinderHeightCoordinateTensors
import Cartan.Lib.UnitCylinderCoordinateJets

noncomputable section

open Function Filter Topology Matrix
open scoped ContDiff InnerProductSpace Matrix.Norms.Frobenius

namespace Cartan.CayleyFiniteCylinderJets

open AngularCylinder CylinderCoordinateGramJets CylinderTangentGramExpansion FoldedSharpDistanceCharts

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048

variable {Base Space Value : Type*} [NormedAddCommGroup Base] [NormedSpace ℝ Base]
  [NormedAddCommGroup Space] [NormedSpace ℝ Space] [NormedAddCommGroup Value] [NormedSpace ℝ Value]

abbrev fiber (field : Base × Space → Value) (base : Base) (point : Space) := field (base,point)

theorem fiberDerivative {field : Base × Space → Value} {site : Base × Space} {order : ℕ}
    (reg : ContDiffAt ℝ (order + 1 : ℕ) field site) :
    ContDiffAt ℝ order (fun arg : Base × Space => fderiv ℝ (fiber field arg.1) arg.2) site := by
  apply ContDiffAt.fderiv (g := Prod.snd) (n := ((order + 1 : ℕ) : WithTop ℕ∞)) _ contDiffAt_snd (by simp)
  exact reg.comp (f := fun arg : (Base × Space) × Space => (arg.1.1,arg.2)) _ (contDiffAt_fst.fst.prodMk contDiffAt_snd)

variable {field : Base × Point 6 → ℝ} {site : Base × Point 6}

theorem gradient_regular {order : ℕ} (reg : ContDiffAt ℝ (order + 1 : ℕ) field site) :
    ContDiffAt ℝ order (fun arg : Base × Point 6 => grad (fiber field arg.1) arg.2) site := by
  have time := (fiberDerivative reg).clm_apply (contDiffAt_const (c := ((1,0) : Point 6)))
  have spatial : ContDiffAt ℝ order (fun arg : Base × Point 6 => fderiv ℝ (fun vec => field (arg.1,arg.2.1,vec)) arg.2.2) site := by
    apply ContDiffAt.fderiv (g := fun arg : Base × Point 6 => arg.2.2) (n := ((order+1 : ℕ) : WithTop ℕ∞)) _ (by fun_prop) (by simp)
    exact reg.comp (f := fun arg : (Base × Point 6) × Vec 6 => (arg.1.1,arg.1.2.1,arg.2)) _ (by fun_prop)
  have gx := (InnerProductSpace.toDual ℝ (Vector 6)).symm.contDiff.contDiffAt.comp _ spatial
  have vector : ContDiffAt ℝ order (fun arg : Base × Point 6 => arg.2.2) site := by fun_prop
  exact time.prodMk (gx.sub ((vector.inner ℝ gx).smul vector))

theorem hessian_regular {order : ℕ} (reg : ContDiffAt ℝ ((order + 1 + 1 : ℕ) : WithTop ℕ∞) field site) :
    ContDiffAt ℝ order (fun arg : Base × Point 6 => Contact.hessianMap (fiber field arg.1) arg.2) site := by
  have dg := fiberDerivative (gradient_regular reg)
  have tangentS : ContDiffAt ℝ order (fun arg : Base × Point 6 => Contact.tangentMap arg.2) site := by unfold Contact.tangentMap; fun_prop
  exact ((((Contact.cylPairMap.precompR (Point 6)).flip).contDiff.contDiffAt.comp _ tangentS).clm_comp
    (dg.clm_comp tangentS))

theorem third_regular (reg : ContDiffAt ℝ 3 field site) {first second last : Base × Point 6 → Point 6}
    (fc : ContinuousAt first site) (sc : ContinuousAt second site) (lc : ContinuousAt last site) :
    ContinuousAt (fun arg => fderiv ℝ (Contact.hessianMap (fiber field arg.1)) arg.2 (first arg) (second arg) (last arg)) site := by
  have dg := (fiberDerivative (order := 0) (hessian_regular (order := 1) reg)).continuousAt
  exact ((dg.clm_apply fc).clm_apply sc).clm_apply lc

structure Readout (chart : Coords 6 → Point 6) (height : Point 6 → ℝ) (metric : Coords 6 → SqMat 6)
    (pos : Coords 6) : Prop where
  smooth : ContDiffAt ℝ 3 chart pos
  unit : ∀ᶠ coord in 𝓝 pos, ‖(chart coord).2‖ = 1
  regular : ContDiffAt ℝ 3 height (chart pos)
  reads : height ∘ chart =ᶠ[𝓝 pos] fun coord => coord 2
  gram : metric =ᶠ[𝓝 pos] gramField chart
  rank : IsUnit (metric pos).det

variable {chart : Coords 6 → Point 6} {height : Point 6 → ℝ} {metric : Coords 6 → SqMat 6} {pos : Coords 6}

theorem Readout.nearby (patch : Readout chart height metric pos) : ∀ᶠ coord in 𝓝 pos, Readout chart height metric coord := by
  have continuousM := ((gram_diff patch.smooth).congr_of_eventuallyEq patch.gram).continuousAt
  have detMap : Continuous (det : SqMat 6 → ℝ) := Continuous.matrix_det (A := id (α := SqMat 6)) continuous_id
  have detCont := detMap.continuousAt.comp (f := metric) continuousM
  filter_upwards [patch.smooth.eventually (by decide),patch.unit.eventually_nhds,
    patch.smooth.continuousAt.tendsto (patch.regular.eventually (by decide)),patch.reads.eventually_nhds,patch.gram.eventually_nhds,
    detCont.eventually_ne patch.rank.ne_zero] with coord smooth unit regular reads gram detNe
  exact ⟨smooth,unit,regular,reads,gram,isUnit_iff_ne_zero.mpr detNe⟩

theorem Readout.columns_tangent (patch : Readout chart height metric pos) (index : Fin 6) :
    IsCylTangent (chart pos) (column chart pos index) := tangent_column (patch.smooth.differentiableAt (by decide)) patch.unit index

theorem Readout.entries (patch : Readout chart height metric pos) (row col : Fin 6) :
    metric pos row col = pairing (column chart pos row) (column chart pos col) :=
  congrFun (congrFun patch.gram.self_of_nhds row) col

theorem Readout.project_acceleration (patch : Readout chart height metric pos) (row col : Fin 6) :
    tangent (chart pos) (acceleration chart pos row col) = ∑ index, christoffel metric pos index row col • column chart pos index := by
  rw [projected_expansion patch.unit.self_of_nhds patch.columns_tangent patch.entries patch.rank]
  simp_rw [← connection patch.smooth patch.gram row col]

theorem Readout.gradient_pair (patch : Readout chart height metric pos) (index : Fin 6) :
    pairing (grad height (chart pos)) (column chart pos index) = axis index 2 := by
  have eqn := UnitCylinderCoordinateJets.height_pair (patch.smooth.differentiableAt (by decide))
    (patch.regular.differentiableAt (by decide)) patch.unit patch.reads index
  simpa only [column,UnitCylinderCoordinateJets.column,axis,UnitCylinderCoordinateJets.axis,Pi.single_apply,eq_comm] using eqn

private theorem grad_diff {height : Point 6 → ℝ} {point : Point 6} (smooth : ContDiffAt ℝ 3 height point) : DifferentiableAt ℝ (grad height) point := by
  have reg : ContDiffAt ℝ 3 (fun arg : ℝ × Point 6 => height arg.2) (0,point) := smooth.comp (f := Prod.snd) _ contDiffAt_snd
  exact ((gradient_regular (order := 2) reg).comp (f := fun vec => (0,vec)) point (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by decide)

private theorem hess_diff {height : Point 6 → ℝ} {point : Point 6} (smooth : ContDiffAt ℝ 3 height point) : DifferentiableAt ℝ (Contact.hessianMap height) point := by
  have reg : ContDiffAt ℝ 3 (fun arg : ℝ × Point 6 => height arg.2) (0,point) := smooth.comp (f := Prod.snd) _ contDiffAt_snd
  exact ((hessian_regular (order := 1) reg).comp (f := fun vec => (0,vec)) point (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by decide)

theorem Readout.hessian_entry (patch : Readout chart height metric pos) (row col : Fin 6) :
    heightHessian metric pos row col = Contact.hessianMap height (chart pos) (column chart pos row) (column chart pos col) := by
  have fSmooth := patch.regular
  have chartDiff := patch.smooth.differentiableAt (by norm_num)
  have gradDiff := grad_diff fSmooth
  have gradComp : DifferentiableAt ℝ (fun coord => grad height (chart coord)) pos := gradDiff.comp pos chartDiff
  have constPair : (fun coord => pairing (grad height (chart coord)) (column chart coord col)) =ᶠ[𝓝 pos]
      fun _ => axis col 2 := patch.nearby.mono fun _ nearby => nearby.gradient_pair col
  have slope := pair_column gradComp (column_diff patch.smooth col) row
  have flat : column (fun coord => pairing (grad height (chart coord)) (column chart coord col)) pos row = 0 := by
    change fderiv ℝ _ pos (axis row) = 0
    rw [constPair.fderiv_eq]; simp
  rw [flat] at slope
  have chain : column (fun coord => grad height (chart coord)) pos row =
      fderiv ℝ (grad height) (chart pos) (column chart pos row) :=
    DFunLike.congr_fun (gradDiff.hasFDerivAt.comp pos chartDiff.hasFDerivAt).fderiv _
  have gradTan := grad_mem patch.unit.self_of_nhds height
  have correction : pairing (grad height (chart pos)) (acceleration chart pos row col) = christoffel metric pos 2 row col := by
    rw [← Contact.pair_tangent_right gradTan, patch.project_acceleration, pair_sum]
    simp [patch.gradient_pair, axis, Pi.single_apply, mul_ite]
  change 0 = pairing (grad height (chart pos)) (acceleration chart pos row col) +
    pairing (column (fun coord => grad height (chart coord)) pos row) (column chart pos col) at slope
  rw [correction, chain] at slope
  rw [Contact.hessianMap_apply, hessian, tangent_fixed (patch.columns_tangent row), tangent_fixed (patch.columns_tangent col)]
  change -christoffel metric pos 2 row col = _
  linarith only [slope]

theorem Readout.third_entry (patch : Readout chart height metric pos) (index row col : Fin 6) :
    heightThird metric pos index row col = fderiv ℝ (Contact.hessianMap height) (chart pos)
      (column chart pos index) (column chart pos row) (column chart pos col) := by
  let form : Coords 6 → Point 6 →L[ℝ] Point 6 →L[ℝ] ℝ := fun coord => Contact.hessianMap height (chart coord)
  let vel := fun idx coord => column chart coord idx
  have fieldDiff := hess_diff patch.regular
  have chartDiff := patch.smooth.differentiableAt (by norm_num)
  have formDiff : DifferentiableAt ℝ form pos := DifferentiableAt.comp (g := Contact.hessianMap height) (f := chart) pos fieldDiff chartDiff
  have velDiff (idx : Fin 6) : DifferentiableAt ℝ (vel idx) pos := column_diff patch.smooth idx
  have near (left right : Fin 6) : (fun coord => heightHessian metric coord left right) =ᶠ[𝓝 pos]
      fun coord => form coord (vel left coord) (vel right coord) :=
    patch.nearby.mono fun _ nearby => nearby.hessian_entry left right
  have hessDiff := matrix_diff (field := heightHessian metric) (fun left right =>
    (((formDiff.clm_apply (velDiff left)).clm_apply (velDiff right)).congr_of_eventuallyEq (near left right)))
  have chain : fderiv ℝ form pos (axis index) = fderiv ℝ (Contact.hessianMap height) (chart pos) (column chart pos index) :=
    DFunLike.congr_fun (fderiv_comp (g := Contact.hessianMap height) (f := chart) pos fieldDiff chartDiff) (axis index)
  have firstTerm : form pos (acceleration chart pos index row) (vel col pos) =
      ∑ slot, christoffel metric pos slot index row * heightHessian metric pos slot col := by
    rw [show form pos (acceleration chart pos index row) (vel col pos) =
        form pos (tangent (chart pos) (acceleration chart pos index row)) (vel col pos) from by
      simp only [form, Contact.hessianMap_apply, hessian, tangent_fixed (tangent_mem patch.unit.self_of_nhds _)]]
    rw [patch.project_acceleration]
    simp only [map_sum, ContinuousLinearMap.sum_apply, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul,
      patch.hessian_entry, form, vel]
  have lastTerm : form pos (vel row pos) (acceleration chart pos index col) =
      ∑ slot, christoffel metric pos slot index col * heightHessian metric pos row slot := by
    rw [show form pos (vel row pos) (acceleration chart pos index col) =
        form pos (vel row pos) (tangent (chart pos) (acceleration chart pos index col)) from by
      simp only [form, Contact.hessianMap_apply, hessian, tangent_fixed (tangent_mem patch.unit.self_of_nhds _)]]
    rw [patch.project_acceleration]
    simp only [map_sum, map_smul, smul_eq_mul, patch.hessian_entry, form, vel]
  unfold heightThird
  rw [matrix_entry hessDiff]
  unfold column
  rw [(near row col).fderiv_eq, Contact.eval_deriv (formDiff.clm_apply (velDiff row)) (velDiff col),
    Contact.eval_deriv formDiff (velDiff row)]
  simp only [ContinuousLinearMap.add_apply, Finset.sum_add_distrib]
  change form pos (vel row pos) (acceleration chart pos index col) +
    (form pos (acceleration chart pos index row) (vel col pos) +
    fderiv ℝ form pos (axis index) (vel row pos) (vel col pos)) - _ = _
  rw [firstTerm, lastTerm, show fderiv ℝ form pos (axis index) = _ from chain]
  dsimp only [vel, column]
  ring

end Cartan.CayleyFiniteCylinderJets
