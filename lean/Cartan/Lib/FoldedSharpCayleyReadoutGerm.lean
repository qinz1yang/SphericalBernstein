import Cartan.Lib.FoldedPrescribedChartReadout

noncomputable section

open Set Filter Topology Matrix
open scoped ContDiff InnerProductSpace Matrix.Norms.Frobenius

namespace Cartan.FoldedSharpCayleyReadoutGerm

open AngularCylinder Folded FoldedSharpLevelCoordinates
open BindingCayleyColumns CoreSlabOrbitCoordinates FoldedPrescribedCayleyChart
open FoldedPrescribedChartReadout FoldedLevelRayCalculus

variable {param : ℝ} {points : Field (Vec 3)} {sectionMap : Field (Vec 4)} {height : Field ℝ}
variable {graph : LevelGraph 6} {rotation : FoldedBindingDisk.Rotation} {reverse : Bool}

theorem chart_smooth {site : Coords 6} (positive : 0 < param) (spatial : ContDiffAt ℝ 3 (tubeChart points) site) :
    ContDiffAt ℝ 2 (signedChart points param rotation reverse false) site := by
  have timeSmooth : ContDiffAt ℝ 2 (fun coord : Coords 6 => clock param (coord 0)) site := by
    simp only [clock,stripTime,ite_eq_right positive.ne']
    fun_prop
  unfold signedChart
  simp only [show sign false = 1 from rfl,one_smul]
  exact ((contDiffAt_const (c := sign reverse)).mul timeSmooth).prodMk
    ((rotate rotation).contDiff.contDiffAt.comp site (spatial.of_le (show (2 : WithTop ℕ∞) ≤ 3 by norm_num)))

theorem chart_metric_at {site : Coords 6} (positive : 0 < param) (spatial : DifferentiableAt ℝ (tubeChart points) site)
    (rotation : FoldedBindingDisk.Rotation) (reverse : Bool) (row col : Fin 6) :
    let velocity := coordinateDeriv (signedChart points param rotation reverse false) site
    tubeMetric points param site row col = pairing (velocity row) (velocity col) := by
  have columns (index : Fin 6) : coordinateDeriv (signedChart points param rotation reverse false) site index =
      (sign reverse * (if index = 0 then (timeRate param (site 0))⁻¹ else 0),
       sign false • rotate rotation (coordinateDeriv (tubeChart points) site index)) := by
    have temporal : HasDerivAt (fun arg => clock param ((Function.update site index arg) 0))
        (if index = 0 then (timeRate param (site 0))⁻¹ else 0) (site index) := by
      by_cases same : index = 0
      · subst index; simpa using clock_rate positive (site 0)
      · simp only [Function.update_of_ne (Ne.symm same),ite_eq_right same]; exact hasDerivAt_const ..
    have angular := (rotate rotation).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _
      (UnitCylinderChartCometric.line_rate spatial index)
    exact ((temporal.const_mul (sign reverse)).prodMk (angular.const_smul (sign false))).deriv
  dsimp only
  rw [columns, columns]
  simp only [pairing,real_inner_smul_left,real_inner_smul_right,LinearIsometryEquiv.inner_map_map,tubeMetric,Matrix.of_apply]
  cases reverse <;> by_cases hr : row = 0 <;> by_cases hc : col = 0 <;> simp [sign,hr,hc,pow_two,add_comm]

theorem chart_presented (positive : 0 < param) (pres : Presentation param sectionMap height graph)
    {site : Coords 6} (inside : |site 1| < Real.pi / 6) (small : |site 2| < 1 / 2 ^ 22)
    (rotation : FoldedBindingDisk.Rotation) (reverse : Bool) :
    let chart := signedChart (sectionSlice sectionMap) param rotation reverse false
    ∀ᶠ coord in 𝓝 site, chart coord ∈ graph.tube ∧ ‖(chart coord).2‖ = 1 ∧ graph.distance (chart coord) = coord 2 := by
  dsimp only
  have labelNear : ∀ᶠ coord in 𝓝 site, |coord 1| < Real.pi / 6 :=
    ((continuous_apply (1 : Fin 6)).abs.continuousAt).eventually_lt continuousAt_const inside
  have ampNear : ∀ᶠ coord in 𝓝 site, |coord 2| < 1 / 2 ^ 22 :=
    ((continuous_apply (2 : Fin 6)).abs.continuousAt).eventually_lt continuousAt_const small
  filter_upwards [labelNear,ampNear] with coord valid narrow
  have labelOK : coord 1 ∈ SharpContinuation.labels := ⟨(abs_lt.mp valid).1.le,(abs_lt.mp valid).2.le⟩
  have timeOK : |sign reverse * clock param (coord 0)| = stripTime param (Real.exp (coord 0)) := by
    change _ = clock param (coord 0)
    cases reverse <;> simp [sign,abs_of_pos (clock_pos positive _)]
  have facts := pres.on_ray (coord 0) (coord 1) labelOK (coord 2) narrow (rotation * rotationAt coord) _ timeOK
  have placed : signedChart (sectionSlice sectionMap) param rotation reverse false coord =
      (sign reverse * clock param (coord 0), orbitRay sectionMap (rotation * rotationAt coord) (coord 0) (coord 1) (coord 2)) := by
    unfold signedChart
    rw [chart_rotated,show sign false = 1 from rfl,one_smul,rotate_product]
    rfl
  rw [placed]
  exact ⟨facts.1,facts.2.1,facts.2.2.1⟩

theorem chart_base (rotation : FoldedBindingDisk.Rotation) (reverse : Bool) (logq label amplitude : ℝ) :
    signedChart (sectionSlice sectionMap) param rotation reverse false (BindingCayleyColumns.center logq label amplitude) =
      (sign reverse * clock param logq, orbitRay sectionMap rotation logq label amplitude) := by
  unfold signedChart
  rw [chart_center,show sign false = 1 from rfl,one_smul]
  rfl

theorem choose_sheet {logq time : ℝ} (equation : |time| = stripTime param (Real.exp logq)) :
    ∃ reverse : Bool, sign reverse * clock param logq = time := by
  change |time| = clock param logq at equation
  by_cases nonneg : 0 ≤ time
  · exact ⟨false,by simpa [sign,abs_of_nonneg nonneg] using equation.symm⟩
  · exact ⟨true,by rw [abs_of_neg (lt_of_not_ge nonneg)] at equation; simp [sign,← equation]⟩

end Cartan.FoldedSharpCayleyReadoutGerm
