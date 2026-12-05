import Cartan.Proof.cartan_folded_binding_polar_meridian
import Cartan.Lib.BindingLevelPolarRayLimits
import Cartan.Lib.BindingPolarMetricModel
import Cartan.Lib.CylinderTailWeight
import Cartan.Lib.ShortMeridianFrame

noncomputable section

open Set Filter Metric Topology
open scoped ContDiff InnerProductSpace

namespace Cartan.BindingSheetPolarSlopes

open Folded FoldedCenterPreparation FoldedBindingCollar SharpContinuation BindingPolarMetricModel

theorem polar_length_bound {param sectionMap} (polar : PolarFrame param sectionMap)
    (positive : 0 < param) : ∃ width > (0 : ℝ), ∀ time label,
      label ∈ Ioo 0 (Real.pi / 6) → radiusAt param time < width →
      ‖derivAxis 1 (sectionSlice sectionMap) time label‖ ≤ 2 := by
  let entry := fun site : ℝ × ℝ => gram polar (site.1, site.2, 0) 1 1
  have near (label : ℝ) (valid : label ∈ Icc 0 (Real.pi / 6)) :
      ∀ᶠ site in 𝓝 ((0 : ℝ), label), entry site < 4 := by
    have smooth := gram_continuous polar (site := (0, label, 0)) ⟨le_rfl, polar.positive.le⟩ valid
    have cont : ContinuousAt entry (0, label) :=
      (continuousAt_pi.mp (continuousAt_pi.mp smooth 1) 1).comp
        (f := fun site : ℝ × ℝ => (site.1, site.2, (0 : ℝ))) (x := (0, label)) (continuousAt_fst.prodMk
        (continuousAt_snd.prodMk continuousAt_const))
    exact cont.eventually_lt_const (by simp [entry, gram_zero polar valid, Matrix.diagonal])
  have uniform := isCompact_Icc.eventually_forall_of_forall_eventually
    (P := fun radial label => entry (radial, label) < 4) near
  obtain ⟨width, widthPos, bound⟩ := Metric.mem_nhds_iff.mp uniform
  refine ⟨min width polar.width, lt_min widthPos polar.positive, ?_⟩
  intro time label valid short
  let radial := radiusAt param time
  have radPos : 0 < radial := BindingCollarRadiusCalculus.radius_pos positive time
  obtain ⟨small, inside⟩ := lt_min_iff.mp short
  have labelMem := Ioo_subset_Icc_self valid
  have size := bound (show radial ∈ ball 0 width by simpa [Real.dist_eq, abs_of_pos radPos] using small)
    label labelMem
  let site : Site := (radial, label, 0)
  have line := ((angular_smooth polar (site := site) ⟨radPos.le, inside.le⟩ labelMem).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt (f := fun angle : ℝ => (radial, angle, 0)) label
      ((hasDerivAt_const label radial).prodMk ((hasDerivAt_id' label).prodMk (hasDerivAt_const label 0)))
  have same : sectionSlice sectionMap time =ᶠ[𝓝 label] (fun angle => angular polar (radial, angle, 0)) := by
    filter_upwards [isOpen_Ioo.mem_nhds valid] with angle angleMem
    simpa [angular, radial] using (polar.samples time angle angleMem inside).1
  have tangent : derivAxis 1 (sectionSlice sectionMap) time label = column polar site 1 :=
    same.deriv_eq.trans line.deriv
  change ⟪column polar site 1, column polar site 1⟫_ℝ + (if (1 : Fin 3) = 0 ∧ (1 : Fin 3) = 0 then _ else 0) < 4 at size
  norm_num [real_inner_self_eq_norm_sq] at size
  rw [tangent]
  nlinarith only [size, norm_nonneg (column polar site 1)]

theorem jet_components {param : ℝ} {sectionMap : Field (Vec 4)} {height : Field ℝ}
    (positive : 0 < param) (jet : ClosedJet param sectionMap height) {time label : ℝ}
    (valid : label ∈ Ioo 0 (Real.pi / 6))
    (immersed : 0 < ‖derivAxis 1 (sectionSlice sectionMap) time label‖) :
    |derivAxis 0 height time label| ≤
        (1 + 2 * ‖derivAxis 0 (sectionSlice sectionMap) time label‖) / 120000 ∧
      |derivAxis 1 height time label| ≤ ‖derivAxis 1 (sectionSlice sectionMap) time label‖ / 120000 := by
  let tangent := derivAxis 1 (sectionSlice sectionMap) time label
  let radial := derivAxis 0 (sectionSlice sectionMap) time label
  let rate := timeRate param time
  let velocity := rate • radial
  let normal := sliceNormal (sectionSlice sectionMap) time label
  let speed := ⟪velocity, normal⟫_ℝ
  let drift := ⟪velocity, tangent⟫_ℝ / ‖tangent‖ ^ 2
  let along := derivAxis 1 height time label
  let across := derivAxis 0 height time label
  have rateGe : 1 ≤ rate := CylinderTailWeight.rate_ge_one positive.le time
  have ratePos : 0 < rate := zero_lt_one.trans_le rateGe
  have gate := (Real.sqrt_le_iff.mp (jet.2 time label valid)).2
  change (rate * across - drift * along) ^ 2 / (1 + speed ^ 2) + along ^ 2 / ‖tangent‖ ^ 2 ≤ _ at gate
  have angleSq := (div_le_iff₀ (sq_pos_of_pos immersed)).mp
    ((le_add_of_nonneg_left (by positivity)).trans gate)
  have angle : |along| ≤ ‖tangent‖ / 120000 := abs_le_of_sq_le_sq (by linarith only [angleSq]) (by positivity)
  have residualSq := (div_le_iff₀ (show 0 < 1 + speed ^ 2 by positivity)).mp
    ((le_add_of_nonneg_right (by positivity)).trans gate)
  have residual : |rate * across - drift * along| ≤ (1 + |speed|) / 120000 :=
    abs_le_of_sq_le_sq (by nlinarith only [residualSq, sq_abs speed, abs_nonneg speed]) (by positivity)
  have speedLe : |speed| ≤ ‖velocity‖ := (abs_real_inner_le_norm ..).trans
    ((mul_le_mul_of_nonneg_left (ShortMeridianFrame.direction_norm_le _) (norm_nonneg velocity)).trans_eq (mul_one _))
  have driftLe : |drift| * ‖tangent‖ ≤ ‖velocity‖ := by
    dsimp only [drift]
    rw [abs_div, abs_of_pos (sq_pos_of_pos immersed), sq, div_mul_eq_div_div, div_mul_cancel₀ _ immersed.ne']
    exact (div_le_iff₀ immersed).mpr (abs_real_inner_le_norm ..)
  have productLe : |drift * along| ≤ ‖velocity‖ / 120000 := by
    rw [abs_mul]
    calc
      _ ≤ |drift| * (‖tangent‖ / 120000) := mul_le_mul_of_nonneg_left angle (abs_nonneg _)
      _ ≤ _ := by linarith only [driftLe]
  have sumLe := abs_add_le (rate * across - drift * along) (drift * along)
  rw [sub_add_cancel, abs_mul, abs_of_pos ratePos] at sumLe
  have velEq : ‖velocity‖ = rate * ‖radial‖ := by simp only [velocity, norm_smul, Real.norm_eq_abs, abs_of_pos ratePos]
  refine ⟨?_, angle⟩
  change |across| ≤ (1 + 2 * ‖radial‖) / 120000
  apply le_of_mul_le_mul_left (a := rate) _ ratePos
  nlinarith only [sumLe, residual, productLe, speedLe, velEq, rateGe]

theorem uniform_collar {moving : MovingData} {param : ℝ} (positive : 0 < param)
    (tube : BufferedTube moving param) {rows : BandRows} (caps : SmoothCapRows (fittedRows moving param) rows)
    (buffer : SectionBuffer (roundSection moving rows)) :
    ∃ width > (0 : ℝ), width ≤ 1 / 2 ∧ ∀ height : Field ℝ,
      ClosedJet param (roundSection moving rows) height → ∀ time label,
      label ∈ Ioo 0 (Real.pi / 6) → radiusAt param time < width →
      |derivAxis 0 height time label| / (1 - radiusAt param time ^ 2) ≤ 2 / 120000 ∧
      |derivAxis 1 height time label| ≤ 2 / 120000 := by
  obtain ⟨polar⟩ := Proof.cartan_folded_binding_polar_meridian moving param positive tube rows caps buffer
  obtain ⟨first, firstPos, firstBound⟩ := BindingLevelPolarRayLimits.positive_control positive tube
    (fun band => (caps band).1) buffer polar (eps := 1/4) (by norm_num)
  obtain ⟨second, secondPos, secondBound⟩ := polar_length_bound polar positive
  refine ⟨min (min first second) (1/2), lt_min (lt_min firstPos secondPos) (by norm_num), min_le_right .., ?_⟩
  intro height jet time label valid small
  obtain ⟨widths, half⟩ := lt_min_iff.mp small
  obtain ⟨shortFirst, shortSecond⟩ := lt_min_iff.mp widths
  obtain ⟨velocity, derivative, size⟩ := (firstBound time label 0 (Ioo_subset_Icc_self valid) shortFirst
    (by simpa using firstPos)).2.2
  have radial : ‖derivAxis 0 (sectionSlice (roundSection moving rows)) time label‖ ≤ 1/4 := by
    rw [← derivative.deriv] at size
    simpa [derivAxis, parallelSlice] using size
  have signed : label ∈ labels := ⟨by linarith [valid.1, Real.pi_pos], valid.2.le⟩
  have immersed := norm_pos_iff.mpr (FoldedEndpointAngularFrame.log_immersed buffer time signed)
  obtain ⟨timeLe, labelLe⟩ := jet_components positive jet valid immersed
  have radiusPos := BindingCollarRadiusCalculus.radius_pos positive time
  have radiusSq := mul_self_le_mul_self radiusPos.le half.le
  have scale : 3/4 ≤ 1 - radiusAt param time ^ 2 := by nlinarith only [radiusSq]
  refine ⟨(div_le_iff₀ (by linarith only [scale])).mpr (by linarith only [radial, timeLe, scale]), ?_⟩
  exact labelLe.trans (by linarith only [secondBound time label valid shortSecond])

end Cartan.BindingSheetPolarSlopes
