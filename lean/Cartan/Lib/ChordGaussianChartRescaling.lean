import Cartan.Lib.ChordGaussianTangentIntegral
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology

namespace Cartan.ChordGaussianChartRescaling

set_option maxHeartbeats 1000000 in
theorem rescale_chart {dim amb : ℕ} {chart : Vec dim → Vec amb} {weight : Vec dim → ℝ}
    {base : Vec dim} {piece : Set (Vec dim)} {lower : ℝ} (hpos : 0 < lower)
    (hp : IsCompact piece) (hb : piece ∈ 𝓝 base) (hc : ContinuousOn chart piece)
    (hw : ContinuousOn weight piece) (hd : DifferentiableAt ℝ chart base)
    (hlower : ∀ point ∈ piece, lower * ‖point - base‖ ≤ ‖chart point - chart base‖) :
    Tendsto (fun radius : ℝ => (radius ^ dim)⁻¹ * ∫ point in piece,
      weight point * Real.exp (-(‖radius⁻¹ • (chart point - chart base)‖ ^ 2)))
      (𝓝[>] 0) (𝓝 (∫ point, weight base * Real.exp (-(‖fderiv ℝ chart base point‖ ^ 2)))) := by
  classical
  let cut (radius : ℝ) := piece.indicator (fun point => weight point *
    Real.exp (-(‖radius⁻¹ • (chart point - chart base)‖ ^ 2)))
  let scaled (radius : ℝ) (point : Vec dim) := cut radius (base + radius • point)
  have hcut (radius : ℝ) : Measurable (cut radius) := by
    have inside : ContinuousOn (fun point => weight point *
        Real.exp (-(‖radius⁻¹ • (chart point - chart base)‖ ^ 2))) piece := by fun_prop
    exact inside.measurable_piecewise continuous_zero.continuousOn hp.measurableSet
  obtain ⟨bound, hbound⟩ := hp.bddAbove_image hw.norm
  have hbound' (point) (hpoint : point ∈ piece) : ‖weight point‖ ≤ bound :=
    hbound (mem_image_of_mem _ hpoint)
  have hbound0 : 0 ≤ bound := (norm_nonneg _).trans (hbound' base (mem_of_mem_nhds hb))
  have hdom (radius : ℝ) (hr : 0 < radius) (point : Vec dim) :
      ‖scaled radius point‖ ≤ bound * Real.exp (-(lower ^ 2) * ‖point‖ ^ 2) := by
    let pos := base + radius • point
    by_cases hm : pos ∈ piece
    · change ‖piece.indicator _ pos‖ ≤ _
      rw [indicator_of_mem hm, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      apply mul_le_mul (hbound' pos hm) _ (Real.exp_pos _).le hbound0
      apply Real.exp_le_exp.mpr
      have h := hlower pos hm
      have hnorm : lower * ‖point‖ ≤ ‖radius⁻¹ • (chart pos - chart base)‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr).le, le_inv_mul_iff₀ hr]
        simpa [pos, norm_smul, Real.norm_of_nonneg hr.le, mul_left_comm, mul_assoc] using h
      nlinarith [sq_nonneg (lower * ‖point‖), pow_le_pow_left₀ (mul_nonneg hpos.le (norm_nonneg _)) hnorm 2]
    · change ‖piece.indicator _ pos‖ ≤ _
      rw [indicator_of_notMem hm, norm_zero]
      positivity
  have hlim (point : Vec dim) : Tendsto (fun radius => scaled radius point) (𝓝[>] 0)
      (𝓝 (weight base * Real.exp (-(‖fderiv ℝ chart base point‖ ^ 2)))) := by
    have hmove : Tendsto (fun radius : ℝ => base + radius • point) (𝓝[>] 0) (𝓝 base) := by
      have cont : Continuous (fun radius : ℝ => base + radius • point) := by fun_prop
      simpa only [zero_smul, add_zero] using (cont.tendsto 0).mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    have hslope := (hd.hasFDerivAt.hasLineDerivAt point).tendsto_slope_zero_right
    have hweight := (hw.continuousAt hb).tendsto.comp hmove
    apply (hweight.mul (Real.continuous_exp.continuousAt.tendsto.comp ((hslope.norm.pow 2).neg))).congr'
    filter_upwards [hmove.eventually hb] with radius hr
    simp only [Function.comp_apply, scaled, cut, indicator_of_mem hr]
  have hDCT : Tendsto (fun radius => ∫ point, scaled radius point) (𝓝[>] 0)
      (𝓝 (∫ point, weight base * Real.exp (-(‖fderiv ℝ chart base point‖ ^ 2)))) := by
    apply tendsto_integral_filter_of_dominated_convergence (F := scaled)
      (fun point : Vec dim => bound * Real.exp (-(lower ^ 2) * ‖point‖ ^ 2))
    · apply Eventually.of_forall
      intro radius
      have cont : Continuous (fun point : Vec dim => base + radius • point) := by fun_prop
      exact ((hcut radius).comp cont.measurable).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with radius hr
      exact .of_forall (hdom radius hr)
    · exact (ChordGaussianTangentIntegral.gaussian_integrable dim (sq_pos_of_pos hpos)).const_mul bound
    · exact .of_forall hlim
  apply hDCT.congr'
  filter_upwards [self_mem_nhdsWithin] with radius (hr : 0 < radius)
  change (∫ point, (fun shift => cut radius (base + shift)) (radius • point)) = _
  rw [Measure.integral_comp_smul_of_nonneg (volume : Measure (Vec dim))
    (fun shift => cut radius (base + shift)) radius (hR := hr.le), finrank_euclideanSpace_fin,
    smul_eq_mul, integral_add_left_eq_self (cut radius) base]
  simp only [cut, integral_indicator hp.measurableSet]

end Cartan.ChordGaussianChartRescaling
