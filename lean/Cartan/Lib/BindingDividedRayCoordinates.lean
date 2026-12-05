import Cartan.Lib.BindingDividedPolarJet
import Cartan.Lib.BindingLevelPolarRayLimits
import Cartan.Lib.BindingRadiusDifferential

noncomputable section

open Set Filter Topology Metric
open scoped ContDiff InnerProductSpace

namespace Cartan.BindingDividedRayCoordinates

open Folded FoldedCenterPreparation FoldedBindingCollar SharpContinuation BindingDiskAngularInversion
open BindingPolarMetricModel BindingDividedPolarJet BindingDividedRayJet

set_option maxHeartbeats 900000

abbrev location (param time label amp : ℝ) : Site := (radiusAt param time, label, amp)

def valueAt {param sectionMap} (polar : PolarFrame param sectionMap) (scalar : Vec 5 → ℝ) (site : Site) :=
  scalar (site.1 • matrixPart (angular polar site)) / site.1

def gradientAt {param sectionMap} (polar : PolarFrame param sectionMap) (scalar : Vec 5 → ℝ) (site : Site) :=
  fderiv ℝ scalar (site.1 • matrixPart (angular polar site))

def partialAt {param sectionMap} (polar : PolarFrame param sectionMap) (scalar : Vec 5 → ℝ) (site : Site) :=
  part polar site (valueAt polar scalar site) (gradientAt polar scalar site)

variable {data : MovingData} {param : ℝ} {rows : BandRows}
variable (positive : 0 < param) (tube : BufferedTube data param) (regular : ∀ band, ContDiff ℝ ∞ (rows band))
variable (buffer : SectionBuffer (roundSection data rows)) (polar : PolarFrame param (roundSection data rows))

include positive tube regular buffer

theorem ray_eq {time label : ℝ} (small : radiusAt param time < polar.width)
    (valid : label ∈ Icc 0 (Real.pi/6)) (amp : ℝ) :
    parallelSlice (sectionSlice (roundSection data rows)) time label amp = angular polar (location param time label amp) :=
  BindingLevelPolarRayLimits.model_closed positive tube regular buffer polar small amp valid

theorem equation_eq (scalar : Vec 5 → ℝ) {time label : ℝ} (small : radiusAt param time < polar.width)
    (valid : label ∈ Icc 0 (Real.pi/6)) (amp : ℝ) :
    dividedEquation param (roundSection data rows) scalar ((time,label),amp) =
      angular polar (location param time label amp) 2 - valueAt polar scalar (location param time label amp) := by
  dsimp only [dividedEquation]; rw [ray_eq positive tube regular buffer polar small valid amp]; rfl

theorem time_ray {time label : ℝ} (small : radiusAt param time < polar.width)
    (valid : label ∈ Icc 0 (Real.pi/6)) (amp : ℝ) :
    HasDerivAt (fun arg => parallelSlice (sectionSlice (roundSection data rows)) arg label amp)
      (column polar (location param time label amp) 0) time := by
  have radial := BindingRadiusDifferential.radial_deriv positive time
  have diff := (angular_smooth polar (site := location param time label amp)
    ⟨(BindingRadiusDifferential.radius_pos positive _).le,small.le⟩ valid).differentiableAt (by simp)
  have path := radial.prodMk ((hasDerivAt_const time label).prodMk (hasDerivAt_const time amp))
  have der := diff.hasFDerivAt.comp_hasDerivAt (f := fun arg => location param arg label amp) time path
  apply der.congr_of_eventuallyEq
  filter_upwards [radial.continuousAt.eventually_lt continuousAt_const small] with arg smaller
  exact ray_eq positive tube regular buffer polar smaller valid amp

theorem label_ray {time label : ℝ} (small : radiusAt param time < polar.width)
    (valid : label ∈ Ioo 0 (Real.pi/6)) (amp : ℝ) :
    HasDerivAt (fun arg => parallelSlice (sectionSlice (roundSection data rows)) time arg amp)
      (column polar (location param time label amp) 1) label := by
  have diff := (angular_smooth polar (site := location param time label amp)
    ⟨(BindingRadiusDifferential.radius_pos positive _).le,small.le⟩ (Ioo_subset_Icc_self valid)).differentiableAt (by simp)
  have path := (hasDerivAt_const label (radiusAt param time)).prodMk ((hasDerivAt_id label).prodMk (hasDerivAt_const label amp))
  have der := diff.hasFDerivAt.comp_hasDerivAt (f := fun arg => location param time arg amp) label path
  apply der.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds valid.1 valid.2] with arg inside
  exact ray_eq positive tube regular buffer polar small (Ioo_subset_Icc_self inside) amp

theorem angle_ray {time label : ℝ} (small : radiusAt param time < polar.width)
    (valid : label ∈ Icc 0 (Real.pi/6)) (amp : ℝ) :
    HasDerivAt (fun arg => parallelSlice (sectionSlice (roundSection data rows)) time label arg)
      (column polar (location param time label amp) 2) amp := by
  have diff := (angular_smooth polar (site := location param time label amp)
    ⟨(BindingRadiusDifferential.radius_pos positive _).le,small.le⟩ valid).differentiableAt (by simp)
  have path := (hasDerivAt_const amp (radiusAt param time)).prodMk ((hasDerivAt_const amp label).prodMk (hasDerivAt_id amp))
  have der := diff.hasFDerivAt.comp_hasDerivAt (f := fun arg => location param time label arg) amp path
  exact der.congr_of_eventuallyEq (Eventually.of_forall (ray_eq positive tube regular buffer polar small valid))

omit tube regular buffer in
private theorem scaled_time {time : ℝ} : HasDerivAt (radiusAt param)
    (radiusAt param time * scaleRate (radiusAt param time) 0) time := by
  apply (BindingRadiusDifferential.radial_deriv positive time).congr_deriv
  simp [scaleRate]; ring

private theorem disk_diff {width bound : ℝ} {scalar : Vec 5 → ℝ} (disk : DiskBounds width bound scalar)
    {time label : ℝ} (valid : label ∈ Icc 0 (Real.pi/6)) (inside : radiusAt param time < width) (amp : ℝ) :
    DifferentiableAt ℝ scalar (radiusAt param time • matrixPart
      (parallelSlice (sectionSlice (roundSection data rows)) time label amp)) := by
  have full : label ∈ labels := ⟨by linarith [valid.1,Real.pi_pos],valid.2⟩
  have mem := matrix_mem (BindingRadiusDifferential.radius_pos positive time) inside
    (FoldedEndpointAngularFrame.parallel_unit tube regular buffer time full amp)
  exact (disk.smooth.contDiffAt (isOpen_ball.mem_nhds mem)).differentiableAt (by simp [Round.smoothOrder])

attribute [local irreducible] roundSection sectionSlice parallelSlice radiusAt angular column

theorem time_equation {width bound : ℝ} {scalar : Vec 5 → ℝ} (disk : DiskBounds width bound scalar)
    {time label : ℝ} (small : radiusAt param time < polar.width) (inside : radiusAt param time < width)
    (valid : label ∈ Icc 0 (Real.pi/6)) (amp : ℝ) :
    HasDerivAt (fun arg => dividedEquation param (roundSection data rows) scalar ((arg,label),amp))
      (partialAt polar scalar (location param time label amp) 0) time := by
  have der := read_derivative (ray := fun arg => parallelSlice (sectionSlice (roundSection data rows)) arg label amp)
    (radial := radiusAt param) (BindingRadiusDifferential.radius_pos positive time) (scaled_time positive)
    (time_ray positive tube regular buffer polar small valid amp) (disk_diff positive tube regular buffer disk valid inside amp)
  simpa only [dividedEquation, matrixPart_apply, partialAt, part, valueAt, gradientAt, ray_eq positive tube regular buffer polar small valid amp] using der

theorem label_equation {width bound : ℝ} {scalar : Vec 5 → ℝ} (disk : DiskBounds width bound scalar)
    {time label : ℝ} (small : radiusAt param time < polar.width) (inside : radiusAt param time < width)
    (valid : label ∈ Ioo 0 (Real.pi/6)) (amp : ℝ) :
    HasDerivAt (fun arg => dividedEquation param (roundSection data rows) scalar ((time,arg),amp))
      (partialAt polar scalar (location param time label amp) 1) label := by
  have radial : HasDerivAt (fun _ : ℝ => radiusAt param time) (radiusAt param time * scaleRate (radiusAt param time) 1) label := by
    simpa [scaleRate] using (hasDerivAt_const label (radiusAt param time))
  have der := read_derivative (ray := fun arg => parallelSlice (sectionSlice (roundSection data rows)) time arg amp)
    (radial := fun _ => radiusAt param time) (BindingRadiusDifferential.radius_pos positive time) radial
    (label_ray positive tube regular buffer polar small valid amp) (disk_diff positive tube regular buffer disk (Ioo_subset_Icc_self valid) inside amp)
  simpa only [dividedEquation, matrixPart_apply, partialAt, part, valueAt, gradientAt, ray_eq positive tube regular buffer polar small (Ioo_subset_Icc_self valid) amp] using der

theorem angle_equation {width bound : ℝ} {scalar : Vec 5 → ℝ} (disk : DiskBounds width bound scalar)
    {time label : ℝ} (small : radiusAt param time < polar.width) (inside : radiusAt param time < width)
    (valid : label ∈ Icc 0 (Real.pi/6)) (amp : ℝ) :
    HasDerivAt (fun arg => dividedEquation param (roundSection data rows) scalar ((time,label),arg))
      (partialAt polar scalar (location param time label amp) 2) amp := by
  have radial : HasDerivAt (fun _ : ℝ => radiusAt param time) (radiusAt param time * scaleRate (radiusAt param time) 2) amp := by
    simpa [scaleRate] using (hasDerivAt_const amp (radiusAt param time))
  have der := read_derivative (ray := fun arg => parallelSlice (sectionSlice (roundSection data rows)) time label arg)
    (radial := fun _ => radiusAt param time) (BindingRadiusDifferential.radius_pos positive time) radial
    (angle_ray positive tube regular buffer polar small valid amp) (disk_diff positive tube regular buffer disk valid inside amp)
  simpa only [dividedEquation, matrixPart_apply, partialAt, part, valueAt, gradientAt, ray_eq positive tube regular buffer polar small valid amp] using der

omit tube regular buffer in
theorem clock_eq (time : ℝ) : clock (radiusAt param time) = timeRate param time := by
  have nonneg : 0 ≤ (timeRate param time)⁻¹ := by unfold timeRate; positivity
  rw [clock, ← BindingRadiusDifferential.time_inverse_sq positive time, Real.sqrt_sq nonneg, inv_inv]

theorem slope_le {width bound : ℝ} {scalar : Vec 5 → ℝ} (disk : DiskBounds width bound scalar)
    {time label : ℝ} (small : radiusAt param time < polar.width) (inside : radiusAt param time < width)
    (valid : label ∈ Ioo 0 (Real.pi/6)) (amp : ℝ) :
    slopeSq param (roundSection data rows) (fun time label => dividedEquation param (roundSection data rows) scalar ((time,label),amp)) time label ≤
      majorant polar (location param time label amp)
        (partialAt polar scalar (location param time label amp) 0) (partialAt polar scalar (location param time label amp) 1) := by
  let points := sectionSlice (roundSection data rows)
  let slice := measureSlice points param time label
  let site := location param time label amp
  let center := location param time label 0
  have dcTime : derivAxis 0 points time label = column polar center 0 := by
    change deriv (fun arg => points arg label) time = _
    simpa only [parallelSlice, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero] using
      (time_ray positive tube regular buffer polar small (Ioo_subset_Icc_self valid) 0).deriv
  have dcLabel : derivAxis 1 points time label = column polar center 1 := by
    change deriv (points time) label = _
    simpa only [parallelSlice, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero] using
      (label_ray positive tube regular buffer polar small valid 0).deriv
  have leq : slice.length = length polar site := congrArg norm dcLabel
  have deq : slice.drift = drift polar site := by
    change ⟪timeRate param time • derivAxis 0 points time label, derivAxis 1 points time label⟫_ℝ / ‖derivAxis 1 points time label‖ ^ 2 =
      ⟪clock (radiusAt param time) • column polar center 0, column polar center 1⟫_ℝ / ‖column polar center 1‖ ^ 2
    rw [dcLabel,dcTime,clock_eq positive time]
  let field := fun time label => dividedEquation param (roundSection data rows) scalar ((time,label),amp)
  have dt : derivAxis 0 field time label = partialAt polar scalar site 0 :=
    (time_equation positive tube regular buffer polar disk small inside (Ioo_subset_Icc_self valid) amp).deriv
  have dl : derivAxis 1 field time label = partialAt polar scalar site 1 :=
    (label_equation positive tube regular buffer polar disk small inside valid amp).deriv
  change (timeRate param time * derivAxis 0 field time label - slice.drift * derivAxis 1 field time label) ^ 2 /
    (1 + slice.speed ^ 2) + (derivAxis 1 field time label) ^ 2 / slice.length ^ 2 ≤ _
  unfold majorant
  rw [dt, dl, leq, deq, ← clock_eq positive time]
  exact add_le_add_left (div_le_self (sq_nonneg _) (by linarith [sq_nonneg slice.speed])) _

end Cartan.BindingDividedRayCoordinates
