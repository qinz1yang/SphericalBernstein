import Cartan.Lib.CylinderCoordinateGramJets
import Cartan.Lib.CylinderTangentGramExpansion
import Cartan.Lib.FoldedSharpDistanceCharts

noncomputable section

open Filter Topology Matrix
open scoped ContDiff InnerProductSpace Matrix.Norms.Frobenius

namespace Cartan.CylinderHeightCoordinateTensors

open AngularCylinder CylinderCoordinateGramJets CylinderTangentGramExpansion FoldedSharpDistanceCharts

set_option backward.isDefEq.respectTransparency false

structure Patch (chart : Coords 6 → Point 6) (field : Point 6 → ℝ) (metric : Coords 6 → SqMat 6)
    (pos : Coords 6) : Prop where
  smooth : ContDiffAt ℝ 3 chart pos
  unit : ∀ᶠ coord in 𝓝 pos, ‖(chart coord).2‖ = 1
  regular : ∀ᶠ coord in 𝓝 pos, ContDiffAt ℝ ∞ field (chart coord)
  reads : field ∘ chart =ᶠ[𝓝 pos] fun coord => coord 2
  gram : metric =ᶠ[𝓝 pos] gramField chart
  rank : IsUnit (metric pos).det

variable {chart : Coords 6 → Point 6} {field : Point 6 → ℝ} {metric : Coords 6 → SqMat 6} {pos : Coords 6}

theorem Patch.nearby (patch : Patch chart field metric pos) : ∀ᶠ coord in 𝓝 pos, Patch chart field metric coord := by
  have continuousM := ((gram_diff patch.smooth).congr_of_eventuallyEq patch.gram).continuousAt
  have detMap : Continuous (det : SqMat 6 → ℝ) := Continuous.matrix_det (A := id (α := SqMat 6)) continuous_id
  have detCont : ContinuousAt (fun coord => (metric coord).det) pos := detMap.continuousAt.comp (f := metric) continuousM
  filter_upwards [patch.smooth.eventually (by simp), patch.unit.eventually_nhds,
    patch.regular.eventually_nhds, patch.reads.eventually_nhds, patch.gram.eventually_nhds,
    detCont.eventually_ne patch.rank.ne_zero] with coord smooth unit regular reads gram detNe
  exact ⟨smooth, unit, regular, reads, gram, isUnit_iff_ne_zero.mpr detNe⟩

theorem Patch.columns_tangent (patch : Patch chart field metric pos) (index : Fin 6) :
    IsCylTangent (chart pos) (column chart pos index) :=
  tangent_column (patch.smooth.differentiableAt (by norm_num)) patch.unit index

theorem Patch.entries (patch : Patch chart field metric pos) (row col : Fin 6) :
    metric pos row col = pairing (column chart pos row) (column chart pos col) :=
  congrFun (congrFun patch.gram.self_of_nhds row) col

theorem Patch.project_acceleration (patch : Patch chart field metric pos) (row col : Fin 6) :
    tangent (chart pos) (acceleration chart pos row col) =
      ∑ index, christoffel metric pos index row col • column chart pos index := by
  rw [projected_expansion patch.unit.self_of_nhds patch.columns_tangent patch.entries patch.rank]
  simp_rw [← connection patch.smooth patch.gram row col]

theorem Patch.gradient_pair (patch : Patch chart field metric pos) (index : Fin 6) :
    pairing (grad field (chart pos)) (column chart pos index) = axis index 2 := by
  have diff := patch.regular.self_of_nhds.differentiableAt (by simp)
  have chain := diff.hasFDerivAt.comp pos (patch.smooth.differentiableAt (by norm_num)).hasFDerivAt
  rw [dot_grad diff (patch.columns_tangent index)]
  calc
    _ = column (field ∘ chart) pos index := (DFunLike.congr_fun chain.fderiv (axis index)).symm
    _ = axis index 2 := by
      unfold column; rw [patch.reads.fderiv_eq]
      exact DFunLike.congr_fun ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) 2).fderiv) _

theorem Patch.hessian_entry (patch : Patch chart field metric pos) (row col : Fin 6) :
    heightHessian metric pos row col = Contact.hessianMap field (chart pos) (column chart pos row) (column chart pos col) := by
  have fSmooth := patch.regular.self_of_nhds
  have chartDiff := patch.smooth.differentiableAt (by norm_num)
  have gradDiff := (gradSmoothAt fSmooth).differentiableAt (by simp)
  have gradComp : DifferentiableAt ℝ (fun coord => grad field (chart coord)) pos := gradDiff.comp pos chartDiff
  have constPair : (fun coord => pairing (grad field (chart coord)) (column chart coord col)) =ᶠ[𝓝 pos]
      fun _ => axis col 2 := patch.nearby.mono fun _ nearby => nearby.gradient_pair col
  have slope := pair_column gradComp (column_diff patch.smooth col) row
  have flat : column (fun coord => pairing (grad field (chart coord)) (column chart coord col)) pos row = 0 := by
    change fderiv ℝ _ pos (axis row) = 0
    rw [constPair.fderiv_eq]; simp
  rw [flat] at slope
  have chain : column (fun coord => grad field (chart coord)) pos row =
      fderiv ℝ (grad field) (chart pos) (column chart pos row) :=
    DFunLike.congr_fun (gradDiff.hasFDerivAt.comp pos chartDiff.hasFDerivAt).fderiv _
  have gradTan := grad_mem patch.unit.self_of_nhds field
  have correction : pairing (grad field (chart pos)) (acceleration chart pos row col) = christoffel metric pos 2 row col := by
    rw [← Contact.pair_tangent_right gradTan, patch.project_acceleration, pair_sum]
    simp [patch.gradient_pair, axis, Pi.single_apply, mul_ite]
  change 0 = pairing (grad field (chart pos)) (acceleration chart pos row col) +
    pairing (column (fun coord => grad field (chart coord)) pos row) (column chart pos col) at slope
  rw [correction, chain] at slope
  rw [Contact.hessianMap_apply, hessian, tangent_fixed (patch.columns_tangent row), tangent_fixed (patch.columns_tangent col)]
  change -christoffel metric pos 2 row col = _
  linarith only [slope]

theorem Patch.third_entry (patch : Patch chart field metric pos) (index row col : Fin 6) :
    heightThird metric pos index row col = fderiv ℝ (Contact.hessianMap field) (chart pos)
      (column chart pos index) (column chart pos row) (column chart pos col) := by
  let form : Coords 6 → Point 6 →L[ℝ] Point 6 →L[ℝ] ℝ := fun coord => Contact.hessianMap field (chart coord)
  let vel := fun idx coord => column chart coord idx
  have fieldDiff := Contact.hessianMap_diff patch.regular.self_of_nhds
  have chartDiff := patch.smooth.differentiableAt (by norm_num)
  have formDiff : DifferentiableAt ℝ form pos := DifferentiableAt.comp (g := Contact.hessianMap field) (f := chart) pos fieldDiff chartDiff
  have velDiff (idx : Fin 6) : DifferentiableAt ℝ (vel idx) pos := column_diff patch.smooth idx
  have near (left right : Fin 6) : (fun coord => heightHessian metric coord left right) =ᶠ[𝓝 pos]
      fun coord => form coord (vel left coord) (vel right coord) :=
    patch.nearby.mono fun _ nearby => nearby.hessian_entry left right
  have hessDiff := matrix_diff (field := heightHessian metric) (fun left right =>
    (((formDiff.clm_apply (velDiff left)).clm_apply (velDiff right)).congr_of_eventuallyEq (near left right)))
  have chain : fderiv ℝ form pos (axis index) = fderiv ℝ (Contact.hessianMap field) (chart pos) (column chart pos index) :=
    DFunLike.congr_fun (fderiv_comp (g := Contact.hessianMap field) (f := chart) pos fieldDiff chartDiff) (axis index)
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

end Cartan.CylinderHeightCoordinateTensors
