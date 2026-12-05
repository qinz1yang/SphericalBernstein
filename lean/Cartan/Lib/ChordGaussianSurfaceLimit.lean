import Cartan.Lib.ChordGaussianAreaChart
import Cartan.Lib.ChordGaussianChartRescaling
import Cartan.Lib.ChordGaussianOffDiagonal

noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology
open Cartan.PhysicalChordGauge Cartan.ChordGaussianSurfaceMass Cartan.ChordGaussianAreaChart
open Cartan.EuclidVar.Analysis.GeometricMeasure.Submanifold

namespace Cartan.ChordGaussianSurfaceLimit

private def heatRadius (scale : ℝ) := Real.sqrt (4 * scale)

private theorem radius_tendsto : Tendsto heatRadius (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have hc : Continuous heatRadius := by unfold heatRadius; fun_prop
    simpa [heatRadius] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  · filter_upwards [self_mem_nhdsWithin] with scale (hs : 0 < scale)
    exact Real.sqrt_pos.mpr (by positivity)

private theorem peak_radius (half : ℕ) {scale : ℝ} (hs : 0 < scale) :
    peak half scale = (Real.pi ^ half)⁻¹ * (heatRadius scale ^ (2 * half))⁻¹ := by
  rw [heatRadius, pow_mul, Real.sq_sqrt (by positivity), peak,
    show 4 * Real.pi * scale = Real.pi * (4 * scale) by ring, mul_pow, one_div, mul_inv_rev, mul_comm]

private theorem exponent_radius {amb : ℕ} (offset : Vec amb) {scale : ℝ} (hs : 0 < scale) :
    -(‖(heatRadius scale)⁻¹ • offset‖ ^ 2) = -(‖offset‖ ^ 2) / (4 * scale) := by
  rw [norm_smul, heatRadius, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
  ring

set_option maxHeartbeats 1000000 in
theorem diagonal {amb half : ℕ} {surface : Set (Vec amb)} (charts : ClosedCharts half surface)
    {density : Vec amb → ℝ} (hc : ContinuousOn density surface) (hn : ∀ point ∈ surface, 0 ≤ density point)
    {anchor : Vec amb} (ha : anchor ∈ surface) :
    Tendsto (moment half surface density anchor) (𝓝[>] 0) (𝓝 (density anchor)) := by
  obtain ⟨domain, hood, chart, hy, hchart⟩ := charts.2.exists_localParametrization ha
  have him : anchor ∈ chart '' domain := by rw [hchart.image_eq]; exact ⟨hy, ha⟩
  obtain ⟨base, hb, rfl⟩ := him
  have hdiff (point) (hpoint : point ∈ domain) : ContDiffAt ℝ 1 chart point :=
    (hchart.contDiffOn.contDiffAt (hchart.isOpen_source.mem_nhds hpoint)).of_le (by decide)
  obtain ⟨lower, hpos, hlow⟩ := chord_lower_near (hdiff base hb).differentiableAt_one
    (hchart.injective_fderiv hb)
  obtain ⟨delta, hdelta, hgood⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (hchart.isOpen_source.mem_nhds hb) hlow)
  let piece := closedBall base delta
  let region := chart '' piece
  have hpc : IsCompact piece := isCompact_closedBall _ _
  have hp : piece ∈ 𝓝 base := closedBall_mem_nhds _ hdelta
  have hd : piece ⊆ domain := fun _ h => (hgood h).1
  have hsub : region ⊆ surface := (image_mono hd).trans (hchart.image_eq ▸ inter_subset_right)
  have hcont := hchart.contDiffOn.continuousOn.mono hd
  have hmeas : MeasurableSet region := (hpc.image_of_continuousOn hcont).measurableSet
  have hreg : region ∈ 𝓝[surface] chart base := image_mem_nhdsWithin hchart hb hp
  let jac := fun point => (fderiv ℝ chart point).normDet
  let weight := fun point => jac point * density (chart point)
  have hjac : ContinuousOn jac piece := fun point hm =>
    (PatchHausdorffArea.continuous_normDet.continuousAt.comp
      ((hdiff point (hd hm)).continuousAt_fderiv (by simp))).continuousWithinAt
  have hw : ContinuousOn weight piece := hjac.mul (hc.comp hcont (fun _ hm => hsub (mem_image_of_mem chart hm)))
  have hscaled := ChordGaussianChartRescaling.rescale_chart (chart := chart) (weight := weight) hpos
    hpc hp hcont hw (hdiff base hb).differentiableAt_one (fun _ hm => (hgood hm).2)
  have hflat := ChordGaussianTangentIntegral.tangent_integral (fderiv ℝ chart base) (hchart.injective_fderiv hb)
  have hcancel : (Real.pi ^ half)⁻¹ *
      (∫ point, weight base * Real.exp (-(‖fderiv ℝ chart base point‖ ^ 2))) = density (chart base) := by
    have hfactor : (∫ point, weight base * Real.exp (-(‖fderiv ℝ chart base point‖ ^ 2))) =
        density (chart base) * (∫ point, jac base * Real.exp (-(‖fderiv ℝ chart base point‖ ^ 2))) := by
      rw [← integral_const_mul]
      congr 1
      funext point
      dsimp only [weight]
      ring
    rw [hfactor, show (∫ point, jac base * Real.exp (-(‖fderiv ℝ chart base point‖ ^ 2))) = _ from hflat]
    field_simp
  have hlocal := (hscaled.comp radius_tendsto).const_mul (Real.pi ^ half)⁻¹
  rw [hcancel] at hlocal
  have hnear : Tendsto (fun scale : ℝ => ∫ point in region,
      density point * kernel half (chart base) point scale ∂areaMeasure half surface)
      (𝓝[>] 0) (𝓝 (density (chart base))) := by
    apply hlocal.congr'
    filter_upwards [self_mem_nhdsWithin] with scale (hs : 0 < scale)
    simp only [Function.comp_apply]
    rw [← mul_assoc, ← peak_radius half hs]
    have hweight : ContinuousOn (fun point => density point * kernel half (chart base) point scale) region :=
      (hc.mono hsub).mul (continuous_kernel half _ scale).continuousOn
    rw [integral_chart hpc.measurableSet hsub (fun point hm => hdiff point (hd hm))
      (fun _ hm => hchart.injective_fderiv (hd hm)) (hchart.injOn.mono hd) hweight
      (fun point hm => mul_nonneg (hn point (hsub hm)) (by unfold kernel peak; positivity)), ← integral_const_mul]
    apply setIntegral_congr_fun hpc.measurableSet
    intro point _
    dsimp only [kernel, weight, jac]
    rw [exponent_radius (chart point - chart base) hs]
    ring
  have hfar := ChordGaussianOffDiagonal.tail_tendsto charts hreg hmeas hc hn
  have hsum := hnear.add hfar
  rw [add_zero] at hsum
  apply hsum.congr'
  apply Eventually.of_forall
  intro scale
  exact integral_add_compl hmeas (integrable_surface charts (hc.mul (continuous_kernel half _ scale).continuousOn))

end Cartan.ChordGaussianSurfaceLimit
