import Cartan.Lib.AngularResidualDensityJet
import Cartan.Lib.AngularResidualVelocity
import Cartan.Lib.AngularFrameDifferential
import Cartan.Lib.AngularChartWeightSmooth

noncomputable section

open Set Topology Filter
open scoped InnerProductSpace ContDiff

namespace Cartan.AngularResidualChartRate

open Cartan.Round Cartan.Axial Cartan.NormalTube Cartan.AngularResidualCurvature
open Cartan.AngularResidualDensityJet Cartan.AngularResidualVelocity Cartan.Angular

theorem first_time_jet {dim amb : ℕ} {family : Parameter dim → Space amb} {base : Space dim}
    (smooth : ContDiffAt ℝ ∞ family (0, base)) (idx : Fin dim) :
    HasDerivAt (fun time => first (slice family time) base idx)
      (first (slice (velocity family) 0) base idx) 0 := by
  let center : Parameter dim := (0, base)
  have near := (smooth.of_le (show 1 ≤ (∞ : ℕ∞ω) by decide)).eventually (by decide)
  have spaceEq : (fun time => first (slice family time) base idx) =ᶠ[𝓝 0]
      fun time => dAlong family (spaceAxis idx) (time, base) := by
    filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds near] with time ht
    change ContDiffAt ℝ 1 family (time, base) at ht
    exact first_eq_dAlong (ht.differentiableAt (by decide)) idx
  have timeEq : slice (velocity family) 0 =ᶠ[𝓝 base] slice (dAlong family (timeAxis dim)) 0 := by
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds near] with coord hc
    change ContDiffAt ℝ 1 family (0, coord) at hc
    exact velocity_eq_dAlong (hc.differentiableAt (by decide))
  have rate := ((contDiffAt_dAlong smooth (spaceAxis idx)).differentiableAt (by simp)).hasFDerivAt.comp (0 : ℝ)
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) (0 : ℝ) base)
  apply (rate.hasDerivAt.congr_of_eventuallyEq spaceEq).congr_deriv
  change dAlong (dAlong family (spaceAxis idx)) (timeAxis dim) center = _
  rw [dAlong_symm smooth, ← first_eq_dAlong ((contDiffAt_dAlong smooth (timeAxis dim)).differentiableAt (by simp))]
  exact congrArg (fun derivMap : Space dim →L[ℝ] Space amb => derivMap (axis idx)) timeEq.fderiv_eq.symm

variable {carrier : Set (Space 7)} {normal : Space 7 → Space 7} {chart : Space 5 → Space 7}
  {domain : Set (Space 5)} {base : Space 5} {speed : Space 7 → ℝ}

def movedChart (normal : Space 7 → Space 7) (chart : Space 5 → Space 7) (speed : Space 7 → ℝ)
    (pair : Parameter 5) := angularDisplace normal (chart pair.2) (pair.1 * speed (chart pair.2))

theorem movedChart_zero (normal : Space 7 → Space 7) (chart : Space 5 → Space 7) (speed : Space 7 → ℝ) :
    slice (movedChart normal chart speed) 0 = chart := by
  funext coord; simp [slice, movedChart, AngularChartWeightSmooth.move_zero_angle]

theorem movedChart_velocity (normal : Space 7 → Space 7) (chart : Space 5 → Space 7) (speed : Space 7 → ℝ) :
    slice (velocity (movedChart normal chart speed)) 0 =
    fun coord => angularVelocity normal (chart coord) (speed (chart coord)) := by
  funext coord; exact (hasDerivAt_angularDisplace normal (chart coord) (speed (chart coord))).deriv

theorem weightInterior {scale : ℝ} (scale_mem : scale ∈ Icc 0 1) (data : IsNormalChart carrier normal chart domain)
    (member : base ∈ domain) (height_pos : 0 < axial (chart base)) :
    0 < 1 - (1 - scale) * axial (normal (chart base)) ^ 2 := by
  nlinarith only [heightTangent_norm_sq data member, sq_nonneg (‖heightTangent normal (chart base)‖),
    sq_pos_of_pos height_pos, mul_nonneg scale_mem.1 (sq_nonneg (axial (normal (chart base))))]

theorem densityRate_chart {scale : ℝ} (scale_mem : scale ∈ Icc 0 1) (data : IsNormalChart carrier normal chart domain)
    (member : base ∈ domain) (test : SmoothAlong 5 carrier speed) (height_mem : axial (chart base) ∈ Ioo 0 1)
    (regular : 0 < ‖sliceProjection normal (chart base)‖) :
    deriv (fun time => weightedElement scale (slice (movedChart normal chart speed) time) base) 0 / areaElement chart base =
      fixedHeightRate scale chart (fun coord => angularVelocity normal (chart coord) (speed (chart coord))) base (normal (chart base)) := by
  let family := movedChart normal chart speed
  let field := fun coord => angularVelocity normal (chart coord) (speed (chart coord))
  have center : slice family 0 = chart := movedChart_zero normal chart speed
  have data' : IsNormalChart carrier normal (slice family 0) domain := center ▸ data
  have heightFixed (time : ℝ) : axial (slice family time base) = axial (slice family 0 base) := by
    rw [center]
    simp only [family, slice, movedChart, angularDisplace, axial, appendReal, WithLp.ofLp_toLp, Fin.snoc_last]
  have jets (idx) : HasDerivAt (fun time => first (slice family time) base idx) (first field base idx) 0 := by
    rw [show field = slice (velocity family) 0 from (movedChart_velocity normal chart speed).symm]
    exact first_time_jet (AngularChartWeightSmooth.smooth_move data test member height_mem regular 0) idx
  have positive : 0 < 1 - (1 - scale) * axial (normal (slice family 0 base)) ^ 2 := by
    rw [center]; exact weightInterior scale_mem data member height_mem.1
  have movedJet : HasDerivAt (fun time => slice family time base) (field base) 0 :=
    hasDerivAt_angularDisplace normal (chart base) (speed (chart base))
  have equality := (hasDerivAt_weightedElement data' member heightFixed movedJet jets positive).deriv
  rw [center] at equality
  change deriv (fun time => weightedElement scale (slice family time) base) 0 / _ = _
  have areaPos : 0 < areaElement chart base := Real.sqrt_pos.mpr (metric_det_pos (data.injective_fderiv member))
  rw [equality, mul_div_cancel_left₀ _ areaPos.ne']

end Cartan.AngularResidualChartRate
