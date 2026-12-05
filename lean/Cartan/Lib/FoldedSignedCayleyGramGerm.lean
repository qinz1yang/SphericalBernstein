import Cartan.Lib.FoldedPrescribedChartReadout
import Cartan.Lib.CylinderCoordinateGramJets
import Cartan.Lib.FoldedSharpLevelCoordinates

noncomputable section

open Filter Set Topology Matrix
open scoped ContDiff InnerProductSpace Matrix.Norms.Frobenius

namespace Cartan.FoldedSignedCayleyGramGerm

open AngularCylinder FoldedSharpLevelCoordinates FoldedPrescribedChartReadout
open FoldedPrescribedCayleyChart FoldedLevelRayCalculus BindingCayleyColumns CoreSlabOrbitCoordinates
open CylinderCoordinateGramJets

set_option backward.isDefEq.respectTransparency false

variable {param : ℝ} {points : Field (Vec 3)} {pos : Coords 6}

theorem smooth_chart (positive : 0 < param) (spatial : ContDiffAt ℝ 3 (tubeChart points) pos)
    (rotation : FoldedBindingDisk.Rotation) (reverse : Bool) :
    ContDiffAt ℝ 3 (signedChart points param rotation reverse false) pos := by
  have temporal : ContDiffAt ℝ 3 (fun coord : Coords 6 => sign reverse * clock param (coord 0)) pos := by
    simp only [clock, stripTime, if_neg positive.ne']; fun_prop
  unfold signedChart
  exact temporal.prodMk (((rotate rotation).contDiff.contDiffAt.comp pos spatial).const_smul (sign false))

theorem gram_at (positive : 0 < param) (spatial : ContDiffAt ℝ 3 (tubeChart points) pos)
    (rotation : FoldedBindingDisk.Rotation) (reverse : Bool) :
    tubeMetric points param pos = gramField (signedChart points param rotation reverse false) pos := by
  let source := signedChart points param rotation reverse false
  have col (index : Fin 6) : column source pos index =
      (sign reverse * (if index = 0 then (timeRate param (pos 0))⁻¹ else 0),
       rotate rotation (coordinateDeriv (tubeChart points) pos index)) := by
    have temporal : HasDerivAt (fun arg => clock param ((Function.update pos index arg) 0))
        (if index = 0 then (timeRate param (pos 0))⁻¹ else 0) (pos index) := by
      by_cases equal : index = 0
      · subst index; simpa using clock_rate positive (pos 0)
      · simp only [Function.update_of_ne (Ne.symm equal), ite_eq_right equal]; exact hasDerivAt_const ..
    have angular := (rotate rotation).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _
      (UnitCylinderChartCometric.line_rate (spatial.differentiableAt (by norm_num)) index)
    rw [← coordinate_eq_column ((smooth_chart positive spatial rotation reverse).differentiableAt (by norm_num))]
    have rate := ((temporal.const_mul (sign reverse)).prodMk (angular.const_smul (sign false))).deriv
    change coordinateDeriv (signedChart points param rotation reverse false) pos index = _
    convert rate using 1
    congr 1; simp [sign]
  ext row right
  change _ = pairing (column source pos row) (column source pos right)
  rw [col, col]
  simp only [pairing, LinearIsometryEquiv.inner_map_map, tubeMetric, Matrix.of_apply]
  cases reverse <;> by_cases hr : row = 0 <;> by_cases hc : right = 0 <;>
    simp [sign, hr, hc, sq, add_comm]

theorem base_value (sectionMap : Field (Vec 4)) (param : ℝ) (rotation : FoldedBindingDisk.Rotation)
    (reverse : Bool) (logq label amplitude : ℝ) :
    signedChart (Folded.sectionSlice sectionMap) param rotation reverse false (center logq label amplitude) =
      (sign reverse * clock param logq, orbitRay sectionMap rotation logq label amplitude) := by
  simp only [signedChart, chart_center, show sign false = 1 from rfl, one_smul]
  rfl

theorem ray_germ {sectionMap : Field (Vec 4)} {height : Field ℝ} {graph : LevelGraph 6}
    (positive : 0 < param) (pres : Presentation param sectionMap height graph)
    {logq label amplitude : ℝ} (inside : |label| < Real.pi / 6) (small : |amplitude| < 1 / 2 ^ 22)
    (rotation : FoldedBindingDisk.Rotation) (reverse : Bool) :
    let source := signedChart (Folded.sectionSlice sectionMap) param rotation reverse false
    ∀ᶠ coord in 𝓝 (center logq label amplitude), source coord ∈ graph.tube ∧
      ‖(source coord).2‖ = 1 ∧ graph.distance (source coord) = coord 2 := by
  intro source
  have labels : ∀ᶠ coord in 𝓝 (center logq label amplitude), coord 1 ∈ Ioo (-(Real.pi/6)) (Real.pi/6) :=
    (continuous_apply (1 : Fin 6)).continuousAt.eventually_mem (isOpen_Ioo.mem_nhds (abs_lt.mp inside))
  have offsets : ∀ᶠ coord in 𝓝 (center logq label amplitude), |coord 2| < 1 / 2 ^ 22 :=
    ((continuous_apply (2 : Fin 6)).abs.continuousAt).eventually_lt continuousAt_const small
  filter_upwards [labels, offsets] with coord hl ha
  let time := sign reverse * clock param (coord 0)
  have ht : |time| = stripTime param (Real.exp (coord 0)) := by
    change |sign reverse * clock param (coord 0)| = clock param (coord 0)
    cases reverse <;> simp [sign, abs_of_pos (clock_pos positive (coord 0))]
  have value := pres.on_ray (coord 0) (coord 1) ⟨hl.1.le,hl.2.le⟩ (coord 2) ha (rotation * rotationAt coord) time ht
  have placed : source coord = (time, orbitRay sectionMap (rotation * rotationAt coord) (coord 0) (coord 1) (coord 2)) := by
    dsimp only [source, signedChart]
    rw [chart_rotated, show sign false = 1 from rfl, one_smul, rotate_product]; rfl
  rw [placed]
  exact ⟨value.1, value.2.1, value.2.2.1⟩

end Cartan.FoldedSignedCayleyGramGerm
