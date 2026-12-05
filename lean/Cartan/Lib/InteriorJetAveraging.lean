import Cartan.Lib.EllipticInteriorRegularity

noncomputable section

open Metric MeasureTheory ContinuousLinearMap Set Filter Cartan.DivergenceJets
open scoped Convolution Topology ContDiff

set_option backward.isDefEq.respectTransparency false

namespace Cartan.InteriorJetAveraging

variable {dim : ℕ} {Target : Type*} [NormedAddCommGroup Target] [NormedSpace ℝ Target]

def bump (dim : ℕ) : ContDiffBump (0 : Space dim) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

def weight (dim : ℕ) := (bump dim).normed volume

def average (scale : ℝ) (value : Space dim → Target) (point : Space dim) : Target :=
  ∫ shift, weight dim shift • value (point - scale • shift)

theorem weight_integrable : Integrable (weight dim) := (bump dim).integrable_normed

theorem weight_nonneg (shift : Space dim) : 0 ≤ weight dim shift := (bump dim).nonneg_normed _

theorem integral_weight : ∫ shift, weight dim shift = 1 := (bump dim).integral_normed

theorem weight_support {shift : Space dim} (hne : weight dim shift ≠ 0) : ‖shift‖ < 1 := by
  have member : shift ∈ Function.support ((bump dim).normed volume) := hne
  rwa [(bump dim).support_normed_eq, mem_ball_zero_iff] at member

theorem integrable_average {value : Space dim → Target} (continuous : Continuous value)
    (scale : ℝ) (point : Space dim) :
    Integrable (fun shift => weight dim shift • value (point - scale • shift)) := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact (bump dim).continuous_normed.smul (continuous.comp (by fun_prop))
  · exact (bump dim).hasCompactSupport_normed.smul_right

theorem norm_average_le {scale : ℝ} {value : Space dim → Target} {point : Space dim} {cap : ℝ}
    (bound : ∀ shift : Space dim, ‖shift‖ < 1 → ‖value (point - scale • shift)‖ ≤ cap) :
    ‖average scale value point‖ ≤ cap := by
  calc
    _ ≤ ∫ shift, weight dim shift * cap := by
      apply norm_integral_le_of_norm_le (weight_integrable.mul_const _)
      filter_upwards with shift
      by_cases hz : weight dim shift = 0
      · simp [hz]
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (weight_nonneg _)]
        exact mul_le_mul_of_nonneg_left (bound shift (weight_support hz)) (weight_nonneg _)
    _ = _ := by rw [integral_mul_const, integral_weight, one_mul]

variable [CompleteSpace Target]

theorem average_sub_const {value : Space dim → Target} (continuous : Continuous value)
    (scale : ℝ) (point : Space dim) (fixed : Target) :
    average scale value point - fixed = average scale (fun pos => value pos - fixed) point := by
  have constInt := (weight_integrable (dim := dim)).smul_const fixed
  have mass : (∫ shift, weight dim shift • fixed) = fixed := by
    rw [integral_smul_const, integral_weight, one_smul]
  simp only [average, smul_sub]
  rw [integral_sub (integrable_average continuous scale point) constInt, mass]

theorem tendsto_average {value : Space dim → Target} (continuous : Continuous value) (point : Space dim) :
    Tendsto (fun scale : ℝ => average scale value point) (𝓝 0) (𝓝 (value point)) := by
  apply Metric.tendsto_nhds.mpr
  intro tol pos
  obtain ⟨rad, radPos, estimate⟩ := Metric.continuousAt_iff.mp (continuous.continuousAt (x := point)) (tol / 2) (half_pos pos)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) radPos] with scale small
  rw [dist_eq_norm, average_sub_const continuous]
  apply lt_of_le_of_lt (norm_average_le _) (half_lt_self pos)
  intro shift shiftSmall
  rw [← dist_eq_norm]
  apply (le_of_lt (estimate ?_))
  rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul]
  rw [mem_ball_zero_iff] at small
  exact (mul_le_of_le_one_right (norm_nonneg _) shiftSmall.le).trans_lt small

theorem average_convolution {scale : ℝ} (nonzero : scale ≠ 0) (value : Space dim → Target) :
    average scale value = (weight dim ⋆[lsmul ℝ ℝ] (fun pos => value (scale • pos))) ∘
      (fun pos => scale⁻¹ • pos) := by
  funext point
  simp [average, convolution_def, Function.comp_def, smul_sub, smul_smul, nonzero]

theorem smooth_average {scale : ℝ} (nonzero : scale ≠ 0) {value : Space dim → Target}
    (continuous : Continuous value) : ContDiff ℝ ∞ (average scale value) := by
  rw [average_convolution nonzero]
  apply ContDiff.comp _ (f := fun pos : Space dim => scale⁻¹ • pos) (by fun_prop)
  exact (bump dim).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
    (bump dim).contDiff_normed (continuous.comp (by fun_prop)).locallyIntegrable

theorem average_fderiv {value : Space dim → Target} (regular : ContDiff ℝ 1 value)
    {cap : ℝ} (bound : ∀ point, ‖fderiv ℝ value point‖ ≤ cap) (scale : ℝ) (point : Space dim) :
    fderiv ℝ (average scale value) point = average scale (fderiv ℝ value) point := by
  let integrand := fun pos shift : Space dim => weight dim shift • value (pos - scale • shift)
  let deriv := fun pos shift : Space dim => weight dim shift • fderiv ℝ value (pos - scale • shift)
  have differentiable (pos shift : Space dim) : HasFDerivAt (fun arg => integrand arg shift) (deriv pos shift) pos := by
    simpa [integrand, deriv, Function.comp_def, Pi.smul_def] using
      (((regular.differentiable one_ne_zero (pos - scale • shift)).hasFDerivAt.comp pos
        ((hasFDerivAt_id pos).sub_const (scale • shift))).const_smul (weight dim shift))
  have result := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := integrand) (F' := deriv) (bound := fun shift => weight dim shift * cap)
    (Metric.ball_mem_nhds point zero_lt_one)
    (.of_forall fun pos => (integrable_average regular.continuous scale pos).aestronglyMeasurable)
    (integrable_average regular.continuous scale point)
    ((integrable_average (regular.continuous_fderiv one_ne_zero) scale point).aestronglyMeasurable)
    (.of_forall fun shift pos _ => by
      change ‖weight dim shift • fderiv ℝ value (pos - scale • shift)‖ ≤ _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (weight_nonneg _)]
      exact mul_le_mul_of_nonneg_left (bound _) (weight_nonneg _))
    (weight_integrable.mul_const cap) (.of_forall fun shift pos _ => differentiable pos shift)
  exact result.fderiv

theorem map_average {Other : Type*} [NormedAddCommGroup Other] [NormedSpace ℝ Other] [CompleteSpace Other]
    (op : Target →L[ℝ] Other) {value : Space dim → Target} (continuous : Continuous value)
    (scale : ℝ) (point : Space dim) :
    op (average scale value point) = average scale (fun pos => op (value pos)) point := by
  unfold average
  rw [← op.integral_comp_comm (integrable_average continuous scale point)]
  simp only [map_smul]

def derivativeMass (dim : ℕ) : ℝ := ∫ shift, ‖fderiv ℝ (weight dim) shift‖

theorem derivativeMass_nonneg : 0 ≤ derivativeMass dim := integral_nonneg fun _ => norm_nonneg _

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem average_variation {value : Space dim → Target} (continuous : Continuous value)
    {cap scale : ℝ} (bound : ∀ point, ‖value point‖ ≤ cap) (positive : 0 < scale)
    (point other : Space dim) :
    ‖average scale value point - average scale value other‖ ≤
      (derivativeMass dim * cap / scale) * ‖point - other‖ := by
  let sampled := fun pos : Space dim => value (scale • pos)
  let action := lsmul ℝ ℝ (E := Target)
  have sampledCont : Continuous sampled := continuous.comp (by fun_prop)
  have kernelReg : ContDiff ℝ 1 (weight dim) := (bump dim).contDiff_normed
  have derivInt : Integrable (fun shift : Space dim => ‖fderiv ℝ (weight dim) shift‖) :=
    ((kernelReg.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport
      ((bump dim).hasCompactSupport_normed.fderiv ℝ)).norm
  have deriv (pos : Space dim) := (bump dim).hasCompactSupport_normed.hasFDerivAt_convolution_left action
    (μ := volume) kernelReg sampledCont.locallyIntegrable pos
  have estimate (pos : Space dim) : ‖fderiv ℝ (weight dim ⋆[action] sampled) pos‖ ≤ derivativeMass dim * cap := by
    rw [weight, (deriv pos).fderiv]
    calc
      _ ≤ ∫ shift : Space dim, ‖fderiv ℝ (weight dim) shift‖ * cap := by
        change ‖∫ shift, action.precompL (Space dim) (fderiv ℝ (weight dim) shift) (sampled (pos - shift))‖ ≤ _
        apply norm_integral_le_of_norm_le (derivInt.mul_const cap)
        filter_upwards with shift
        apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans (bound 0)))
        intro vec
        change ‖fderiv ℝ (weight dim) shift vec • sampled (pos - shift)‖ ≤ _
        rw [norm_smul, mul_right_comm]
        exact mul_le_mul ((fderiv ℝ (weight dim) shift).le_opNorm vec) (bound _) (norm_nonneg _) (by positivity)
      _ = _ := integral_mul_const _ _
  have diff := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun pos _ => (deriv pos).differentiableAt) (fun pos _ => estimate pos)
    (Set.mem_univ (scale⁻¹ • other)) (Set.mem_univ (scale⁻¹ • point))
  rw [average_convolution positive.ne' value]
  simpa [Function.comp_def, weight, sampled, action, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos positive,
    div_eq_mul_inv, mul_assoc] using diff

end Cartan.InteriorJetAveraging
